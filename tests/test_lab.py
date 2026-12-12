"""Check all embedded equations, the reflection steps and BigInt arithmetic."""

import json
import shutil
import subprocess
import unittest
from pathlib import Path

from src import restricted as r

ROOT = Path(__file__).resolve().parents[1]
PAGE = ROOT / "docs/reports/Schur-lab.html"


class Lab(unittest.TestCase):
    @unittest.skipUnless(
        shutil.which("node"), "Node.js required to check embedded JavaScript"
    )
    def test_exact_values(self):
        body = PAGE.read_text()
        self.assertIn((ROOT / "data/Schur545.txt").read_text().strip(), body)
        js = (
            body.split("<script>", 1)[1]
            .split("</script>", 1)[0]
            .rsplit("install();", 1)[0]
        )
        cases = [(k, m) for m in range(3, 80) for k in range(m, 2 * m + 1)]
        cases.extend([(r.onset(m), m) for m in range(80, 1001)])
        cases.extend([(10**12, 8), (10**30, 10**26 + 34), (10**33, 10**33)])
        checks = """
        const rows=[];
        for (let i=0;i<4;i++) reflection(i);
        for (let key of ["eight","repeat","twenty"]){
         for(let t of [4,5])for(let end of [0,1])example(key,end,t);
        }
        for(const [kk,mm] of JSON.parse(require("fs").readFileSync(0,"utf8"))){
         const k=BigInt(kk),m=BigInt(mm);
         rows.push([...exact(k,m),onset(m)].map(String));
        }
        console.log(JSON.stringify(rows));
        """
        result = subprocess.run(
            ["node", "-e", js + checks],
            input=json.dumps([[str(k), str(m)] for k, m in cases]),
            text=True,
            capture_output=True,
            check=True,
        )
        self.assertEqual(
            json.loads(result.stdout),
            [
                [str(r.number(k, m)), str(r.base(k, m)), str(r.onset(m))]
                for k, m in cases
            ],
        )


if __name__ == "__main__":
    unittest.main()
