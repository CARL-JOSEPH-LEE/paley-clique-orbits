# Paley 图中的第二大极大团，为什么过了 23 就只剩两种？

[英文论文](manuscript/main.pdf) · [LaTeX 源码](manuscript/main.tex) · [原问题第 4 问](https://arxiv.org/pdf/2102.03822v3#page=3) · [早期证明与版本记录](NOTICE)

在阶为 $23^2$ 和 $25^2$ 的 Paley 图中，第二大的极大团都恰好有 **13 个点**。如果允许用图的自同构把一种摆法变成另一种，那么前者有四种摆法，后者只有两种。这两种会一直保留下去吗？

**会。对每个不小于 25 的奇素数幂 $q$，恰有两个轨道。** 这里的“极大”指不能再添入任何一个点，“第二大”按不同的大小排序。论文也列出了所有较小参数的轨道代表。证明结合数学推导、Lean 形式化与有限整数计算。

> **Two Orbits at the Clique Gap in Paley Graphs of Square Order**<br>
> Zhongshu Li · [Our Goldbach Community](https://www.goldbach.tech/)

## 一条直线和半个圆

在 $E=\mathbb F_{q^2}$ 上，两个不同的点相邻，当且仅当它们的差是平方元。把 $E$ 看作 $L=\mathbb F_q$ 上的平面。最大团有 $q$ 个点，是一条平方方向的直线。对于 $q>3$，下一档是

$$
m=\frac{q+(q\bmod 4)}2.
$$

[Goryainov、Masley 和 Shalaginov](https://doi.org/10.1016/j.disc.2022.112853) 的第 3 问关注两档之间是否还有别的大小。第 4 问更进一步，要求列出恰好有 $m$ 个点的所有极大团。

取非零的 $\alpha$ 满足 $\alpha^q=-\alpha$，令 $d=(q+1)/2$。

| 模型 | 先取这些点 | 当 $q\equiv3\pmod4$ 时再加 | 与任一最大团的交 |
| --- | --- | --- | --- |
| 直线型 | 直线 $L$ 上与 $\alpha$ 相邻的所有点，以及 $\alpha$ | $-\alpha$ | 最多 $d-1$ 个点，且达到 |
| 圆型 | $\alpha$ 乘以全部 $d$ 次单位根 | 原点 | 最多 3 个点 |

这两种构造及其分式线性对应已有文献。沿直线再加入一个外点后的唯一极大扩张，也可见 [Brouwer 等人的定理 2.1](https://arxiv.org/pdf/2503.09914#page=5)。本文证明，从 25 起，平移并乘以非零平方元就能从这两组代表得到全部解。小参数呈现出清晰的例外。

| $q$ | 3 | 5 | 7 | 9 | 11 | 13 | 17 | 19 | 23 | 从 25 起 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 轨道数 | 1 | 1 | 1 | 3 | 3 | 4 | 9 | 4 | 4 | 2 |

[小阶代表表](computation/SmallOrbits.txt) 的编码见附录 E。前三个参数的两种构造属于同一个轨道，其余六个小参数合计多出 15 个轨道。

## 哪个点是无穷远点？

对 $q\ge25$，给第二大极大团补上无穷远点。两种图形此时可以用同一种射影构型表示。分歧只在于哪个点被指定为无穷远点。论文证明，每个达到这档大小的团都迫使一条射影子直线至少经过 $d$ 个标记点。对极大团，这条子直线唯一。它经过无穷远点就得到直线型，避开无穷远点就得到圆型。

证明最难的是迫使这些点集中。当 $q$ 是素数的高次幂时，部分二项式系数在模素数意义下消失，给出秩约束。对大素数，在移动极点处插值，再限制低次曲线能容纳的标记点数。其余有限区间分别用对称性归约、整数格拉姆矩阵不等式及矩形参数消元解决。

## 两条延伸和一个反例

- **极值超椭圆曲线。** 当 $q\ge25$ 时，在 $\mathbb F_{q^2}$ 上达到 Hasse–Weil 上界或下界的超椭圆曲线，最高两档亏格为 $(q-1)/2$ 与 $\lfloor(q+1)/4\rfloor$。第二档的两种团忘掉无穷远点的标记后，只给出一种射影分支构型。每个符号各有一个同构类。这也给出 [Borges 与 Reis 的问题](https://arxiv.org/pdf/2610.37777v1#page=14) 中额外自同构平凡时的亏格上界。
- **第三大极大团。** 允许直线外出现两对共轭点，就要数两组邻点的交。对充分大的奇素数幂，论文把所有至少为 $q/5$ 的极大团大小归结到一族三次多项式的平方值计数，并从中读出第三大值。这一结论有自己的充分大条件，不能把 25 套在这里。
- **整距离点集。** 当 $q\equiv3\pmod4$ 时，平面上的距离平方就是域范数。主定理解决了 [Kiermaier 与 Kurz 猜想 3(d)](https://arxiv.org/pdf/0804.1285v2#page=11)。同一猜想的 (b) 预言门槛以上不能同时出现相邻的两种大小。我们在 $q=67$ 找到了大小为 21 和 22 的两组极大整距离点集。[完整证书](ConsecutiveIntegralSizes.lean) 逐点排除了任何扩张机会。

## 和前三篇的关系

[第一篇](https://hexagonmath.org/2612.12340v1) 确定第二档的大小。[第二篇](https://hexagonmath.org/2612.12551v1) 给出正密度结构，足以解释充分大参数的行为。[第三篇](https://hexagonmath.org/2612.12694v1) 把密度研究拓展到更一般的幂剩余图，并研究特征函数支撑。本篇处理临界值的全部轨道，给出从哪个参数开始不再有例外的精确答案。

有关先前工作，可参见 [Goryainov 的双轨道猜想](https://sgoryainov.github.io/SUSTech_Conference_2022_Goryainov_slides.pdf#page=26)、[Chen、Goryainov 与 Hu 的小阶研究](https://arxiv.org/abs/2410.04024) 以及 [Brouwer 等人的计算记录](https://arxiv.org/pdf/2503.09914#page=3)。[胡、陈 2026 年中文论文的摘要](https://doi.org/10.13624/j.cnki.issn.1001-7445.2026.0476) 也陈述了双轨道结论并介绍了六种小阶例外。我们只核对到该摘要，未据此断言文献优先权。

## 数学结论与 Lean 证明索引

下列链接锁定提交与行号。已在 Goldbach 发布的证明优先指向相应源码首次出现的公开版本。其余链接指向本仓库。下表中“条件”指把有限素数段的结论作为显式参数传入。没有添加公理来代替这部分计算。

| 结论 | 源码 |
| --- | --- |
| 已知的严格空档 | [PaleyCliqueGap.lean · 第 25–31 行](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/4f1c25f617096d6531fac60acbbfe4bd595a7665/lean/Conjectures/ArxivProblems/PaleyCliqueGap.lean#L25-L31) |
| 两种模型及其极大性 | [Orbit.lean · 第 153–213 行](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c0d46062f2648763b1c7cfdf37b22ee80733e2b4/lean/Conjectures/ArxivProblems/PaleyCliqueOrbits/Orbit.lean#L153-L213) |
| 邻点集确定共轭对 | [Orbit.lean · 第 214–266 行](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c0d46062f2648763b1c7cfdf37b22ee80733e2b4/lean/Conjectures/ArxivProblems/PaleyCliqueOrbits/Orbit.lean#L214-L266) |
| 从子直线恢复模型 | [Orbit.lean · 第 382–499 行](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c0d46062f2648763b1c7cfdf37b22ee80733e2b4/lean/Conjectures/ArxivProblems/PaleyCliqueOrbits/Orbit.lean#L382-L499) |
| 用交数区分轨道 | [Orbit.lean · 第 500–649 行](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c0d46062f2648763b1c7cfdf37b22ee80733e2b4/lean/Conjectures/ArxivProblems/PaleyCliqueOrbits/Orbit.lean#L500-L649) |
| 带符号标记与下降 | [Lift.lean · 第 174–367 行](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c0d46062f2648763b1c7cfdf37b22ee80733e2b4/lean/Conjectures/ArxivProblems/PaleyCliqueOrbits/Lift.lean#L174-L367) |
| 三个小非素数的核验 | [Finite.lean · 第 627–795 行](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c0d46062f2648763b1c7cfdf37b22ee80733e2b4/lean/Conjectures/ArxivProblems/PaleyCliqueOrbits/Finite.lean#L627-L795) |
| 平方参数的端点行秩 | [Square.lean · 第 1044–1154 行](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c0d46062f2648763b1c7cfdf37b22ee80733e2b4/lean/Conjectures/ArxivProblems/PaleyCliqueOrbits/Square.lean#L1044-L1154) |
| 125 的二次分量 | [Cubic.lean · 第 722–1061 行](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c0d46062f2648763b1c7cfdf37b22ee80733e2b4/lean/Conjectures/ArxivProblems/PaleyCliqueOrbits/Cubic.lean#L722-L1061) |
| 125 的严格外部计数 | [Cubic.lean · 第 1724–1763 行](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c0d46062f2648763b1c7cfdf37b22ee80733e2b4/lean/Conjectures/ArxivProblems/PaleyCliqueOrbits/Cubic.lean#L1724-L1763) |
| 125 的全部秩情形 | [Cubic.lean · 第 2316–2348 行](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c0d46062f2648763b1c7cfdf37b22ee80733e2b4/lean/Conjectures/ArxivProblems/PaleyCliqueOrbits/Cubic.lean#L2316-L2348) |
| 343 的严格分量界 | [Higher.lean · 第 674–827 行](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c0d46062f2648763b1c7cfdf37b22ee80733e2b4/lean/Conjectures/ArxivProblems/PaleyCliqueOrbits/Higher.lean#L674-L827) |
| 高次素数幂的端点估计 | [Higher.lean · 第 1036–1095 行](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c0d46062f2648763b1c7cfdf37b22ee80733e2b4/lean/Conjectures/ArxivProblems/PaleyCliqueOrbits/Higher.lean#L1036-L1095) |
| 非素数完整分类 | [PaleyCliqueOrbits.lean · 第 173–238 行](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c0d46062f2648763b1c7cfdf37b22ee80733e2b4/lean/Conjectures/ArxivProblems/PaleyCliqueOrbits.lean#L173-L238) |
| 移动极点与秩关系 | [PaleyPrimeOrbits.lean · 第 348–671 行](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/217e56672abbd2b6eebba5bf2630caaf9e0e84f1/lean/Conjectures/ArxivProblems/PaleyPrimeOrbits.lean#L348-L671) |
| 矩形插值系统 | [PaleyPrimeOrbits.lean · 第 672–888 行](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/217e56672abbd2b6eebba5bf2630caaf9e0e84f1/lean/Conjectures/ArxivProblems/PaleyPrimeOrbits.lean#L672-L888) |
| 交点数估计 | [PaleyPrimeOrbits.lean · 第 899–992 行](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/217e56672abbd2b6eebba5bf2630caaf9e0e84f1/lean/Conjectures/ArxivProblems/PaleyPrimeOrbits.lean#L899-L992) |
| 剩余标记数上界 | [PaleyPrimeOrbits.lean · 第 1129–1267 行](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/217e56672abbd2b6eebba5bf2630caaf9e0e84f1/lean/Conjectures/ArxivProblems/PaleyPrimeOrbits.lean#L1129-L1267) |
| 三轮消元 | [PaleyPrimeOrbits.lean · 第 1351–1525 行](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/217e56672abbd2b6eebba5bf2630caaf9e0e84f1/lean/Conjectures/ArxivProblems/PaleyPrimeOrbits.lean#L1351-L1525) |
| 从 1301 起的素数分类 | [PaleyPrimeOrbits.lean · 第 1526–1613 行](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/217e56672abbd2b6eebba5bf2630caaf9e0e84f1/lean/Conjectures/ArxivProblems/PaleyPrimeOrbits.lean#L1526-L1613) |
| 含有限计算前提的合并定理 | [Branch.lean · 第 48–66 行](https://github.com/CARL-JOSEPH-LEE/paley-clique-orbits/blob/1c4ca902ed6deed33c44a3931137da327fe83e78/Branch.lean#L48-L66) |
| 极值特征和与分支点 | [HyperellipticHeight.lean · 第 69–172 行](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/a8ef01f670590342ce6d22311dc981e18fe7e62d/lean/Conjectures/ArxivProblems/HyperellipticHeight.lean#L69-L172) |
| 统一射影分支构型 | [HyperellipticHeight.lean · 第 227–273 行](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/a8ef01f670590342ce6d22311dc981e18fe7e62d/lean/Conjectures/ArxivProblems/HyperellipticHeight.lean#L227-L273) |
| 最高两档亏格的特征和 | [HyperellipticHeight.lean · 第 364–429 行](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/a8ef01f670590342ce6d22311dc981e18fe7e62d/lean/Conjectures/ArxivProblems/HyperellipticHeight.lean#L364-L429) |
| 第二亏格的条件传递 | [Branch.lean · 第 22–37 行](https://github.com/CARL-JOSEPH-LEE/paley-clique-orbits/blob/1c4ca902ed6deed33c44a3931137da327fe83e78/Branch.lean#L22-L37) |
| 刚性分支的条件上界 | [Branch.lean · 第 81–160 行](https://github.com/CARL-JOSEPH-LEE/paley-clique-orbits/blob/1c4ca902ed6deed33c44a3931137da327fe83e78/Branch.lean#L81-L160) |
| 归约到两对共轭点 | [Reduction.lean · 第 27–111 行](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/632867135e52355eb22ad8ad1dbfad1d00308190/lean/Conjectures/ArxivProblems/PaleyThirdSpectrum/Reduction.lean#L27-L111) |
| 实现每个参数 | [Agreement.lean · 第 220–289 行](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/632867135e52355eb22ad8ad1dbfad1d00308190/lean/Conjectures/ArxivProblems/PaleyThirdSpectrum/Agreement.lean#L220-L289) |
| 二次纤维恒等式 | [Transfer.lean · 第 267–322 行](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/632867135e52355eb22ad8ad1dbfad1d00308190/lean/Conjectures/ArxivProblems/PaleyThirdSpectrum/Transfer.lean#L267-L322) |
| 大团大小谱 | [PaleyThirdSpectrum.lean · 第 59–138 行](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/632867135e52355eb22ad8ad1dbfad1d00308190/lean/Conjectures/ArxivProblems/PaleyThirdSpectrum.lean#L59-L138) |
| 第三大不同极大团大小 | [ThirdPeak.lean · 第 4–71 行](https://github.com/CARL-JOSEPH-LEE/paley-clique-orbits/blob/1c4ca902ed6deed33c44a3931137da327fe83e78/ThirdPeak.lean#L4-L71) |
| 整距离点集相邻大小反例 | [ConsecutiveIntegralSizes.lean · 第 7–103 行](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/8c6d459d4bc3f9e8b1fbd4817955ee17f8c0f943/lean/Conjectures/ArxivProblems/ConsecutiveIntegralSizes.lean#L7-L103) |

## 如何复现

### 1. 验证形式化证明

安装 [elan](https://github.com/leanprover/elan)，在本仓库根目录运行以下命令。Lean 版本为 4.36.0，Mathlib 固定到 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`，其余版本见 `lake-manifest.json`。首次构建需要下载依赖和缓存。

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

审计遍历 68 个本地模块中的 5,628 条定理声明，包含生成的辅助声明。传递公理依赖限于 `propext`、`Classical.choice` 和 `Quot.sound`。原始证明和行号详见 [来源清单](NOTICE)。

- 非素数 $q\ge25$、素数 $p\ge1301$ 的分类可独立在 Lean 中验证。大素数段有两条证明路线。附录 B 的移动极点插值和曲线论估计也服务于下方有限区间。Lean 用六种双次数逐轮消元独立得到相同的分类。
- [合并定理](Branch.lean) 明列 $25\le p<1301$ 的素数段为前提。小阶轨道和有限素数所需的计算在 Lean 之外完成。未将程序输出声明为公理。
- 曲线部分形式化到平方自由多项式、特征和、分支点及坐标变换。曲线、雅可比簇及自同构的几何解释在论文第 4 节。第三档大小公式和 67 阶反例均不依赖有限素数段。

### 2. 复算有限区间

进入 `computation` 目录，使用 Python 3.10 或更高版本，保持断言开启和源码 LF 换行。下列三条命令仅需 Python 标准库。

```sh
cd computation
python -B replay.py small
python -B replay.py systems
python -B replay.py index
```

| 命令参数 | 范围 | 实际核对的内容 |
| --- | --- | --- |
| `small` | 小于 25 的 9 个奇素数幂 | 重新生成全部 30 个轨道代表，与原表逐字节比较 |
| `systems` | 877 至 1297 的 61 个素数 | 分别运行两套独立的整数估计，覆盖附录 B.7 |
| `index` | 251 至 863 的 97 个素数 | 核对轨道编号、区间覆盖与记录一致性，不执行矩阵乘法 |
| `cpu` | 29 至 241 的 44 个素数，另含部分非素数 | 编译并运行四段搜索，比较全部输出摘要 |
| `gram` | 251 至 863 的 97 个素数 | 重新计算格拉姆不等式，按素数核对原始记录 |

后两项耗时较长。存档环境为 64 位 Windows、G++ 16.2.0，处理器支持 BMI2 和 AVX-512。将 `g++` 加入搜索路径，在同一目录运行 `python -B replay.py cpu`。生成器、编译选项和输出校验规则见 [重放程序](computation/replay.py)。

格拉姆计算另需兼容驱动和计算能力为 **12.0** 的 NVIDIA 设备 0，在上述目录安装下列依赖。程序从 `cube/nvidia/cu13/bin/x86_64` 加载运行库。补齐后的矩阵边长为 $\ell$ 时，初始化后须有至少 $21\ell^2+512\cdot 2^{20}$ 字节可用显存。

```sh
python -m pip install --target cube nvidia-cuda-nvrtc==13.5.79 nvidia-cuda-runtime==13.5.76 nvidia-cublas==13.11.0.59
python -B replay.py gram --from-prime 251 --through 263
python -B replay.py gram
```

第二条命令只重放三个素数。第三条命令重放全部区间。原始记录覆盖 681,337 个轨道编号，其中 467,163 个进入矩阵检验，共 536,896 轮，每轮四次整数矩阵乘法。可在 [原始记录](computation/GramRuns.txt) 中逐项核对。只读记录不足以验证不等式。

### 3. 编译英文稿

安装 [Tectonic](https://tectonic-typesetting.github.io/)，回到仓库根目录，执行 `tectonic manuscript/main.tex`。正文编号与附录中的局部公式编号以所属章节为准。

## 署名与许可

作者为 Zhongshu Li。研究、形式化、计算、写作和审阅主要使用了人工智能工具。感谢 Our Goldbach Community、Lean 和 Mathlib 社区。仓库采用 [Apache 2.0 许可](LICENSE)，引用信息见 [CITATION.cff](CITATION.cff)。
