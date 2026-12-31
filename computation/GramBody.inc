
// The last kernel checks a Gram inequality by integer arithmetic only.
// All arrays of points of the four-group are ordered by binary XOR.
static constexpr const char* source=R"CUDA(
using small=signed char;
using byte=unsigned char;
using wide=long long;
struct Mark { int c[6], tag; };

extern "C" __global__ void masks(int n,int m,int mod,int h,const int* rank,const Mark* pt,byte* mask) {
    int i=blockIdx.y*blockDim.y+threadIdx.y;
    int j=blockIdx.x*blockDim.x+threadIdx.x;
    if(i>=m || j>=m) return;
    int bits=0;
    if(i<n && j<n){
        Mark a=pt[i*4];
        for(int g=0;g<4;g++){
            Mark b=pt[4*j+g];
            if(a.tag && a.tag==b.tag) bits|=16<<g;
            bool ok=i!=j||g!=0;
            for(int k=0;k<6 && ok;k++){
                int r=a.c[k]-b.c[k];
                if(rank[r<0?r+mod:r]<h) ok=false;
            }
            if(ok) bits|=1<<g;
        }
    }
    mask[i*m+j]=byte(bits);
}

__device__ __forceinline__ int mix(int x,int y,int z,int w,int g){
    return x+((g&1)?-y:y)+((g&2)?-z:z)+((g==1||g==2)?-w:w);
}

// Copy the strictly lower block triangle to the upper one.
extern "C" __global__ void mirror(int m,int* Q) {
    int i=blockIdx.y%(m/32), j=blockIdx.x;
    if(i<=j) return;
    unsigned off=unsigned(blockIdx.y/(m/32))*unsigned(m*m);
    __shared__ int tile[32][33];
    int x=threadIdx.x,y=threadIdx.y;
    for(int k=0;k<32;k+=8)
        tile[y+k][x]=Q[off+(32*i+y+k)*m+32*j+x];
    __syncthreads();
    for(int k=0;k<32;k+=8)
        Q[off+(32*j+y+k)*m+32*i+x]=tile[x][y+k];
}

// Heuristic only. The resulting signed bytes need no convergence assumption.
extern "C" __global__ void relax(int n,int m,int a,int S,int neg,int pen,
                         const byte* mask,small* X,const int* Q,int initial) {
    int t=blockIdx.x*blockDim.x+threadIdx.x;
    unsigned D=m*m;
    if(t>=D) return;
    int i=t/m,j=t%m;
    if(i>=n||j>=n) {
        for(int k=0;k<4;k++) X[k*D+t]=0;
        return;
    }
    int flags=mask[t],B[4],v[4];
    for(int k=0;k<4;k++) B[k]=initial?0:Q[k*D+t];
    for(int g=0;g<4;g++){
        int sg=mix(B[0],B[1],B[2],B[3],g);
        int P=8*a*S;
        if(g==0 && i==j) v[g]=0;
        else if(flags&(1<<g)) v[g]=P+sg-((flags&(16<<g))?pen:0);
        else v[g]=-int((wide(P+sg)*neg)/1024);
    }
    // Allow arbitrary clipping. Use wide arithmetic for a large unsuccessful trial.
    for(int k=0;k<4;k++){
        wide z=wide(v[0])+((k&1)?-wide(v[1]):v[1])+((k&2)?-wide(v[2]):v[2])
               +((k==1||k==2)?-wide(v[3]):v[3]);
        int w=8*a;
        z=z>=0?(z+w/2)/w:-((-z+w/2)/w);
        X[k*D+t]=small(z>127?127:z< -127?-127:z);
    }
}

// Upper bound the sum of the k-1 greatest positive residuals in each row.
// Round up to an integer bucket and count all excess beyond the last bucket.
extern "C" __global__ void certify(int n,int m,int k,int R,int a,int S,int pen,int unit,
                            const byte* mask,const small* X,const int* Q,wide* upper) {
    __shared__ int hist[256];
    __shared__ wide sum[256];
    int i=blockIdx.x, h=threadIdx.x;
    unsigned D=m*m;
    int P=8*a*S;
    hist[h]=0;
    __syncthreads();
    wide over=0;
    for(int j=h;j<n;j+=256){
        int t=i*m+j, flags=mask[t];
        if(!(flags&15)) continue;
        int V[4];
        for(int s=0;s<4;s++){
            unsigned off=s*D;
            V[s]=Q[off+t]-a*(int(X[off+t])+int(X[off+j*m+i]));
        }
        for(int g=0;g<4;g++) if(flags&(1<<g)){
            int err=mix(V[0],V[1],V[2],V[3],g)+P-((flags&(16<<g))?pen:0);
            if(err<=0) continue;
            if(err>255*unit){over+=err-255*unit;err=255*unit;}
            atomicAdd(hist+((err+unit-1)/unit),1);
        }
    }
    sum[h]=over;
    __syncthreads();
    for(int s=128;s;s/=2){
        if(h<s) sum[h]+=sum[h+s];
        __syncthreads();
    }
    if(h==0){
        int t=i*m+i;
        wide diag=4LL*a*a;
        for(int s=0;s<4;s++) diag+=Q[s*D+t]-2*a*int(X[s*D+t]);
        wide v=sum[0]+diag-wide(k-1)*P;
        if(mask[t]&16) v+=wide(R-1)*pen;
        int left=k-1;
        for(int b=255;b>0 && left;b--){
            int cnt=hist[b];
            if(cnt>left) cnt=left;
            v+=wide(cnt)*unit*b;
            left-=cnt;
        }
        upper[i]=v;
    }
}
)CUDA";

#ifndef NOMINMAX
#define NOMINMAX 1
#endif
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#include <cmath>
#include <chrono>
#include <cstdio>
#include <string>

using ptr=void*;
using i64=long long;
static void safe(int r,int line){
    if(r) {std::cerr<<"API failure "<<r<<" line "<<line<<std::endl;std::exit(3);}
}
#define SAFE(expr) safe((expr),__LINE__)
struct Mark { int c[6], tag; };
static_assert(sizeof(Mark)==28);
template<class... T> auto loadfn(HMODULE dll,const char* name){
    auto r=GetProcAddress(dll,name);
    if(!r) { std::cerr<<"Missing "<<name<<std::endl;std::exit(4); }
    return reinterpret_cast<int(__stdcall*)(T...)>(r);
}
struct Gpu {
    HMODULE drv=LoadLibraryExA("nvcuda.dll",nullptr,LOAD_LIBRARY_SEARCH_SYSTEM32);
    HMODULE blas=LoadLibraryA("cublas64_13.dll");
    HMODULE rtc=LoadLibraryA("nvrtc64_130_0.dll");
    ptr context{},unit{},fMask{},fCopy{},fStep{},fProof{},handle{};
    using stride=long long;
    decltype(loadfn<ptr*,size_t>(drv,"")) alloc=loadfn<ptr*,size_t>(drv,"cuMemAlloc_v2");
    decltype(loadfn<ptr>(drv,"")) release=loadfn<ptr>(drv,"cuMemFree_v2");
    decltype(loadfn<ptr,const void*,size_t>(drv,"")) put=loadfn<ptr,const void*,size_t>(drv,"cuMemcpyHtoD_v2");
    decltype(loadfn<ptr,const void*,size_t>(drv,"")) get=loadfn<ptr,const void*,size_t>(drv,"cuMemcpyDtoH_v2");
    using Launch=int(__stdcall*)(ptr,unsigned,unsigned,unsigned,unsigned,unsigned,unsigned,unsigned,ptr,ptr*,ptr*);
    Launch launch=loadfn<ptr,unsigned,unsigned,unsigned,unsigned,unsigned,unsigned,unsigned,ptr,ptr*,ptr*>(drv,"cuLaunchKernel");
    using Multiply=int(__stdcall*)(ptr,int,int,int,int,int,ptr,ptr,int,int,stride,ptr,int,int,stride,ptr,ptr,int,int,stride,int,int,int);
    Multiply multiply=loadfn<ptr,int,int,int,int,int,ptr,ptr,int,int,stride,ptr,int,int,stride,ptr,ptr,int,int,stride,int,int,int>
        (blas,"cublasGemmStridedBatchedEx");
    Gpu(){
        SAFE(loadfn<unsigned>(drv,"cuInit")(0));
        int device,major,minor;
        SAFE((loadfn<int*,int>(drv,"cuDeviceGet")(&device,0)));
        auto attr=loadfn<int*,int,int>(drv,"cuDeviceGetAttribute");
        SAFE(attr(&major,75,device)); SAFE(attr(&minor,76,device));
        require(major==12 && minor==0);
        SAFE((loadfn<ptr*,int>(drv,"cuDevicePrimaryCtxRetain")(&context,device)));
        SAFE(loadfn<ptr>(drv,"cuCtxSetCurrent")(context));
        SAFE(loadfn<ptr*>(blas,"cublasCreate_v2")(&handle));
        auto create=loadfn<ptr*,const char*,const char*,int,ptr,ptr>(rtc,"nvrtcCreateProgram");
        ptr pr;
        SAFE(create(&pr,source,"GramCheck.cu",0,nullptr,nullptr));
        const char* opts[]={"-arch=sm_120","--std=c++17"};
        int result=loadfn<ptr,int,const char**>(rtc,"nvrtcCompileProgram")(pr,2,opts);
        if(result){
            size_t len;
            SAFE((loadfn<ptr,size_t*>(rtc,"nvrtcGetProgramLogSize")(pr,&len)));
            vector<char> log(len);
            SAFE((loadfn<ptr,char*>(rtc,"nvrtcGetProgramLog")(pr,log.data())));
            std::cerr<<log.data()<<std::endl; std::exit(5);
        }
        size_t len;
        SAFE((loadfn<ptr,size_t*>(rtc,"nvrtcGetCUBINSize")(pr,&len)));
        vector<char> file(len);
        SAFE((loadfn<ptr,char*>(rtc,"nvrtcGetCUBIN")(pr,file.data())));
        SAFE(loadfn<ptr*>(rtc,"nvrtcDestroyProgram")(&pr));
        SAFE((loadfn<ptr*,ptr>(drv,"cuModuleLoadData")(&unit,file.data())));
        auto kernel=loadfn<ptr*,ptr,const char*>(drv,"cuModuleGetFunction");
        SAFE(kernel(&fCopy,unit,"mirror"));
        SAFE(kernel(&fMask,unit,"masks")); SAFE(kernel(&fStep,unit,"relax")); SAFE(kernel(&fProof,unit,"certify"));
    }
    ~Gpu(){
        SAFE(loadfn<ptr>(blas,"cublasDestroy_v2")(handle));
        SAFE(loadfn<ptr>(drv,"cuModuleUnload")(unit));
        SAFE(loadfn<int>(drv,"cuDevicePrimaryCtxRelease_v2")(0));
    }
    void square(int m,ptr X,ptr Q){
        // Row-major byte blocks. Column-major transpose followed by identity.
        // CUDA_R_8I, CUDA_R_32I, CUBLAS_COMPUTE_32I.
        int one=1,none=0;
        i64 D=i64(m)*m;
        int strip=m>=4096?1536:m;
        for(int u=0;u<m;u+=strip){
            int stop=std::min(u+strip,m);
            auto in=static_cast<signed char*>(X)+u*m;
            auto out=static_cast<int*>(Q)+u*m;
            SAFE(multiply(handle,1,0,stop,stop-u,m,&one,X,3,m,D,in,3,m,D,&none,out,10,m,D,4,72,-1));
        }
        if(strip<m) kernel(fCopy,m/32,m/8,32,8,m,Q);
    }
    template<class... T> void kernel(ptr fn,int gx,int gy,int bx,int by,T... v){
        ptr args[]={&v...};
        SAFE(launch(fn,gx,gy,1,bx,by,1,0,nullptr,args,nullptr));
    }
};
struct Space{
    Gpu& gpu;
    int width=0;
    ptr mask{},X{},Q{},pt{},rank{},upper{};
    Space(Gpu& g):gpu(g){
        SAFE(gpu.alloc(&pt,4*24576*sizeof(Mark)));
        SAFE(gpu.alloc(&rank,500000*sizeof(int)));
        SAFE(gpu.alloc(&upper,24576*sizeof(i64)));
    }
    void clear(){
        if(width){
            SAFE(gpu.release(mask)); SAFE(gpu.release(X)); SAFE(gpu.release(Q)); width=0;
        }
    }
    void fit(int m){
        require(m>0 && m<=24576 && m%64==0);
        if(m<=width) return;
        clear();
        size_t D=size_t(m)*m;
        size_t freeMem=0,total=0;
        SAFE((loadfn<size_t*,size_t*>(gpu.drv,"cuMemGetInfo_v2")(&freeMem,&total)));
        require(21*D+512*1024*1024<=freeMem);
        SAFE(gpu.alloc(&mask,D)); SAFE(gpu.alloc(&X,4*D)); SAFE(gpu.alloc(&Q,16*D));
        width=m;
    }
    ~Space(){
        clear();
        SAFE(gpu.release(pt)); SAFE(gpu.release(rank)); SAFE(gpu.release(upper));
    }
};

struct Gram {
    Space& s;
    Gpu& gpu;
    int p;
    Field f;
    Orbits o;
    int ceiling,verbose;
    vector<Mark> pts;
    vector<i64> lines;
    int A[4]={infinity,zero,0,0};
    word id=17;
    word tested=0,passes=0,steps=0;
    double tops=0;
    void save(word u){id=id*11995408973635179863ULL+u;}
    Gram(Space& space,int p,int v):s(space),gpu(s.gpu),p(p),f(p,p),o(f),verbose(v){
        require(f.n<=500000);
        SAFE(gpu.put(s.rank,o.rank.data(),f.n*sizeof(int)));
        int M=p+1;
        int c=0;
        while((c+1)*(c+1)<=4*p) ++c;
        ceiling=2;
        for(int r=3;r<=(M+c)/4;r++){
            int left=(p+p%4)/2+1-r;
            int j=(p%4==3?(left+1)/2:left);
            if(M*r*j<=(M-r)*(M+(j-1)*c)) ceiling=r;
        }
        require(ceiling>=4);
    }
    int tag(int y){
        int x=A[3],z=f.sub(y,x),u=f.sub(f.minus[y],f.minus[x]);
        int pair[4]={y,z,u,f.sub(z,u)};
        int t=0;
        for(int j=0;j<4;j++) if(pair[j]%f.d==0){require(t==0);t=j+1;}
        return t;
    }
    bool keep(int h,int y){
        int x=A[3],z=f.sub(y,x);
        if(o.rank[y]<h||o.rank[z]<h) return false;
        int u=f.sub(f.minus[y],f.minus[x]);
        return o.rank[u]>=h && o.rank[f.sub(z,u)]>=h;
    }
    auto orbit(int x,int y){
        int t=f.ratio(y,x,0);
        return std::array<int,4>{y,f.sub(x,y),t,f.sub(x,t)};
    }
    int get(int h) {
        int x=A[3]=o.list[h][0];
        pts.clear();
        int fixed=0,seen=0;
        for(int y:f.order) if(keep(h,y)){
            ++seen;
            auto group=orbit(x,y);
            if(y!=*std::min_element(group.begin(),group.end())) continue;
            for(int i=0;i<4;i++){
                int z=group[i];
                require(keep(h,z));
                auto again=orbit(x,z);
                for(int j=0;j<4;j++) require(again[j]==group[i^j]);
            }
            if(group[1]==y||group[2]==y||group[3]==y){
                auto r=group;std::sort(r.begin(),r.end());
                fixed+=int(std::unique(r.begin(),r.end())-r.begin());
                continue;
            }
            for(int v:group){
                Mark a;
                a.tag=tag(v);
                require((a.tag!=0)==(tag(y)!=0));
                for(int k=0;k<6;k++) a.c[k]=f.ratio(v,A[pairs[k][0]],A[pairs[k][1]]);
                pts.push_back(a);
            }
        }
        require(int(pts.size())+fixed==seen && fixed<=6);
        return fixed;
    }
    bool certify(int n,int m,int k,int R,int a,int S,int pen,int unit){
        gpu.kernel(gpu.fProof,n,1,256,1,n,m,k,R,a,S,pen,unit,s.mask,s.X,s.Q,s.upper);
        lines.resize(n);
        SAFE(gpu.get(lines.data(),s.upper,n*sizeof(i64)));
        int cnt=(k+3)/4;
        require(cnt<=n);
        std::partial_sort(lines.begin(),lines.begin()+cnt,lines.end(),std::greater<i64>());
        i64 sum=0;
        for(int j=0;j<cnt;j++){
            require(std::llabs(lines[j])<(i64(1)<<51));
            sum+=lines[j]*std::min(k-4*j,4);
        }
        if(verbose>=2) std::cerr<<" "<<double(sum)/(8LL*S*a*k);
        if(sum<0){save(word(sum));return true;}
        return false;
    }
    bool check(int h){
        int fixed=get(h),n=int(pts.size())/4;
        int k=(p+p%4)/2-3-fixed;
        require(k>1);
        save(h); save(n); save(fixed);
        if(4*n<k) return true;
        ++tested;
        int R=ceiling-3;
        int m=(n+63)&~63;
        s.fit(m);
        SAFE(gpu.put(s.pt,pts.data(),4*n*sizeof(Mark)));
        gpu.kernel(gpu.fMask,m/16,m/16,16,16,n,m,f.n,h,s.rank,s.pt,s.mask);
        double prob=0.5*std::pow(1.0-double(h)/o.list.size(),6),neg0=prob/(1-prob);
        double root=std::sqrt(4*n*neg0);
        for(int pass=0;pass<4;pass++){
            int S=pass==1?12:14;
            double frac=pass==0?0.375:pass==1?0.34:pass==2?0.46:0.39;
            double coeff=pass==0?1.59:pass==1?1.48:pass==2?1.63:1.5;
            int a=std::max(1,int(std::round(S*std::max(coeff*root,k*(pass==0?1.14:0.90)))));
            int neg=int(std::round(1024*neg0));
            if(pass==3) neg=std::max(neg,700);
            require(a<=32000 && S<=20 && neg>=0 && neg<=1024);
            int P=8*a*S,pen=int(std::round(P*frac));
            int unit=std::max(1,(P+511)/512);
            if(verbose>=2) std::cerr<<"trial "<<p<<" "<<h<<" "<<n<<" "<<fixed<<" "<<pass<<" "<<a<<" "<<neg<<" "<<R;
            int count=pass?11:7;
            for(int i=0;i<count;i++){
                gpu.kernel(gpu.fStep,(m*m)/256,1,256,1,n,m,a,S,neg,pen,s.mask,s.X,s.Q,int(i==0));
                gpu.square(m,s.X,s.Q);
                tops+=8e-12*m*m*m;
                ++steps;
                if(certify(n,m,k,R,a,S,pen,unit)){
                    if(verbose>=2) std::cerr<<std::endl;
                    passes+=pass;
                    return true;
                }
            }
            if(verbose>=2) std::cerr<<std::endl;
        }
        std::cerr<<"inconclusive "<<p<<" "<<h<<" "<<n<<" "<<fixed<<std::endl;
        return false;
    }
    void run(int a,int b) {
        b=std::min(b,int(o.list.size()));
        require(0<=a && a<b);
        auto begin=std::chrono::steady_clock::now();
        for(int h=a;h<b;h++){
            if(!check(h))std::exit(6);
            if(verbose&&((h-a+1)%100==0||h==b-1)){
                auto elapsed=std::chrono::duration<double>(std::chrono::steady_clock::now()-begin).count();
                std::cerr<<"step "<<p<<" "<<h+1<<" "<<tested<<" "<<passes<<" "<<steps<<" "<<tops<<" "<<elapsed<<std::endl;
            }
        }
        std::cout<<p<<" "<<f.xi<<" "<<ceiling<<" "<<o.list.size()<<" "<<a<<" "<<b<<" "<<tested<<" "<<passes<<" "<<steps<<" "<<id<<std::endl;
    }
};

int main(int argc,char** argv) {
    require(argc==5);
    char path[MAX_PATH]={};
    DWORD len=GetFullPathNameA("cube\\nvidia\\cu13\\bin\\x86_64",MAX_PATH,path,nullptr);
    require(len>0&&len<MAX_PATH&&SetDllDirectoryA(path));
    int p=std::atoi(argv[1]);
    require(p>=173 && p<=877 && p%2);
    Gpu gpu;
    Space space(gpu);
    Gram calc(space,p,std::atoi(argv[4]));
    calc.run(std::atoi(argv[2]),std::atoi(argv[3]));
}
