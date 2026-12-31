"""Generate the host program and embedded CUDA source on standard output."""
from hashlib import sha256
from pathlib import Path
from subprocess import check_output
import sys

here = Path(__file__).resolve().parent
field = check_output([sys.executable, "-B", "Bands.py"], cwd=here)
# Keep identical output under CRLF and LF checkouts.
field = field.replace(b"\r\n", b"\n")
if sha256(field).hexdigest() != "dd0d1ee11c4f76c4774fd59b905f7649d04a57821908f09c2291a7e44764cc88":
    raise SystemExit("unexpected field and orbit generator")
head = field.split(b"template<int W> struct Bits")[0].replace(b"q<=511", b"q<=877")
body = (here / "GramBody.inc").read_text("ascii").encode("ascii")
program = b"#define NATURAL_ORDER\n" + head + body
if sha256(program).hexdigest() != "4b62895b70d5d7e8efc91494c7d92e73818d02b78c838914eab3fabda952918c":
    raise SystemExit("unexpected checker")
sys.stdout.buffer.write(program)
