"""Keep the challenge/comparator and Yukon output aligned with the public claim format."""
import contextlib
import io
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]


class InterfaceTests(unittest.TestCase):
    def test_challenge_matches_claim_and_comparator(self):
        template = (ROOT / "verifier/Challenge.lean.in").read_text()
        self.assertEqual(set(re.findall(r"{{(\w+)}}", template)),
                         {"S", "C", "A", "MESSAGE", "SECRET_KEY", "PUBLIC_KEY", "SIGNATURE"})
        config = json.loads((ROOT / "verifier/comparator.json").read_text())
        names = re.findall(r"^theorem (\w+)", template, re.MULTILINE)
        self.assertEqual(config["theorem_names"],
                         ["ShrincsGolf.Challenge." + name for name in names])
        self.assertEqual(names, ["signature_bytes", "layout_offsets", "algorithm_bytes", "certificate"])
        self.assertEqual(config["definition_names"], ["ShrincsGolf.Challenge.submission"])

    def test_yukon_score_reports_total_verification_cycles(self):
        report = {"status": "verified", "claim": {"S": 8, "C": 16000, "A": 12,
                  "layout": {"message": 0, "secret_key": 32,
                             "public_key": 64, "signature": 96}},
                  "score": (8 << 26) | 12, "algorithm_bytes": 12, "contract_commit": "test-contract"}
        with tempfile.TemporaryDirectory() as directory:
            previous = Path.cwd()
            try:
                os.chdir(directory)
                Path("scripts").mkdir()
                with patch("sys.platform", "linux"), \
                     patch("subprocess.run", return_value=subprocess.CompletedProcess(
                         [], 0, stdout=json.dumps(report))), \
                     patch("subprocess.check_output", return_value="test-contract\n"), \
                     contextlib.redirect_stdout(io.StringIO()):
                    runpy.run_path(str(ROOT / "scripts/run.py"), run_name="__main__")
                score = json.loads(Path("scripts/score.json").read_text())
                self.assertEqual(score, {"score": (8 << 26) | 12, "metrics": {
                    "signatureBytes": 8, "algorithmBytes": 12, "verificationCycles": 16000,
                    "contractCommit": "test-contract", "verified": True}})
            finally:
                os.chdir(previous)


if __name__ == "__main__":
    unittest.main()
