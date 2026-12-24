"""End-to-end extraction and proof-candidate checks on deterministic local fixtures."""
import json
import shutil
import struct
import subprocess
import tempfile
import unittest
from pathlib import Path

from tools.certify import generate
from tools.ingest import Image
from test_ingest import fixture

ROOT = Path(__file__).resolve().parents[1]
# Exact Thumb16 encodings followed by a return marker. The marker is not executed.
CASES = {
    "add": [0x1840],
    "sub": [0x1A40],
    "xor": [0x4048],
    "and": [0x4008],
    "or": [0x4308],
    "mul": [0x4348],
    "identity": [0xBF00],
}


def make_image(words):
    return Image(fixture(code=struct.pack("<" + "H" * len(words), *words)))


class CertificateTests(unittest.TestCase):
    def test_binding(self):
        image = make_image([0x1840, 0x4770])
        src = generate(image.extract("blink"), image.digest, "add")
        self.assertIn(image.digest, src)
        self.assertIn("0x08000000", src)
        self.assertIn("[0x1840]", src)
        self.assertNotIn("0x4770]", src)
        self.assertIn("theorem body_correct (s : State)", src)
        self.assertNotIn("sorry", src)

    def test_reject_outside_shape(self):
        for words in ([0x4770], [0x1840], [0xF000, 0xF800, 0x4770],
                      [0xBF00] * 33 + [0x4770]):
            with self.subTest(words=words):
                img = make_image(words)
                with self.assertRaises(ValueError):
                    generate(img.extract("blink"), img.digest, "add")

    @unittest.skipUnless(shutil.which("lake"), "Lean Lake not installed")
    def test_lean_accepts_true_and_rejects_false(self):
        with tempfile.TemporaryDirectory() as folder:
            folder = Path(folder)
            for spec, words in {**CASES, "multi": [0xBF00, 0x1840]}.items():
                with self.subTest(spec=spec):
                    img = make_image(words + [0x4770])
                    out = folder / f"{spec}.lean"
                    out.write_text(generate(img.extract("blink"), img.digest,
                                            "add" if spec == "multi" else spec))
                    result = subprocess.run(["lake", "env", "lean", str(out)],
                                            cwd=ROOT, capture_output=True, text=True,
                                            timeout=90)
                    self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            for label, words, wrong_spec in [
                ("wrong_arithmetic", [0x1840], "sub"),
                ("unsupported", [0x6001], "identity"),
            ]:
                with self.subTest(label=label):
                    img = make_image(words + [0x4770])
                    out = folder / f"{label}.lean"
                    out.write_text(generate(img.extract("blink"), img.digest, wrong_spec))
                    result = subprocess.run(["lake", "env", "lean", str(out)],
                                            cwd=ROOT, capture_output=True, text=True,
                                            timeout=90)
                    self.assertNotEqual(result.returncode, 0,
                                        "false or unsupported candidate unexpectedly checked")

if __name__ == "__main__":
    unittest.main()
