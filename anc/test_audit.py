"""Regression tests for the two shipped records. All mutations stay in memory."""
from copy import deepcopy
import json
from pathlib import Path
import unittest

from audit import check_estimates, check_record


def corruptions(record):
    """Yield single faults, starting each case from the original record."""
    for fault in ("missing tails", "one tail", "extra tail", "reversed tails",
                  "wrong start", "empty bounds", "one bound", "negative bound",
                  "compensated counts", "unknown side", "missing box",
                  "zero lower bound", "wrong margin kind", "wrong endpoint",
                  "shift", "cutoff", "precision", "gamma", "free", "lattice",
                  "contraction", "inconsistent contraction", "empty coefficients",
                  "truncated row", "opposite sign", "zero coefficient", "inverse bound",
                  "operator", "tail error", "finite error", "sine", "barrier",
                  "positive leaf", "positive margin", "positive tail", "lowest",
                  "Fourier origin", "near sine", "valid but false inverse", "inflated leaf"):
        bad = deepcopy(record)
        tails, profiles, margins = bad["tails"], bad["profiles"], bad["margins"]
        match fault:
            case "missing tails":
                tails.clear()
            case "one tail":
                tails.pop()
            case "extra tail":
                tails.append(tails[-1])
            case "reversed tails":
                tails.reverse()
            case "wrong start":
                tails[1]["from_s"] = "99"
            case "empty bounds":
                tails[0]["half"].clear()
            case "one bound":
                tails[1]["half"].pop()
            case "negative bound":
                tails[0]["half"][0] = "-1"
            case "compensated counts":
                # Keep the sum for one side unchanged.
                assert profiles[0]["side"] == profiles[1]["side"]
                profiles[0]["leaves"] += 1
                profiles[1]["leaves"] -= 1
            case "unknown side":
                profiles.append(dict(profiles[0], side=2))
            case "missing box":
                margins[0]["cover"].pop()
            case "zero lower bound":
                profiles[0]["cover"][0]["lower"] = "0"
            case "wrong margin kind":
                margins[1]["kind"] = "outer"
            case "wrong endpoint":
                margins[2]["right"] = "2"
            case "shift":
                bad["D"] = "1"
            case "cutoff":
                bad["R"] = "7/5"
            case "precision":
                bad["bits"] = 128
            case "gamma":
                bad["gamma"] = "0.0014"
            case "free":
                bad["free"] = "0.153"
            case "lattice":
                bad["lattice"]["Z6"] = "6.39"
            case "contraction":
                bad["operators"]["contraction"] = "2"
            case "inconsistent contraction":
                bad["operators"]["contraction"] = "1.8e-6"
            case "empty coefficients":
                bad["finite"]["coefficients"].clear()
            case "truncated row":
                bad["finite"]["coefficients"][1].pop()
            case "opposite sign":
                bad["finite"]["coefficients"][0][-1] = bad["gamma"]
            case "zero coefficient":
                bad["finite"]["coefficients"][1][4] = "0"
            case "inverse bound":
                bad["finite"]["plus"] = "16.17"
            case "operator":
                bad["operators"]["B"] = "377"
            case "tail error":
                bad["operators"]["tail"] = "1e-10"
            case "finite error":
                bad["operators"]["finite"] = "9e-6"
            case "sine":
                bad["full_sine"] = "0.01"
            case "barrier":
                tails[0]["barrier"] = "1"
            case "positive leaf":
                profiles[0]["cover"][0]["lower"] = "1e-40"
            case "positive margin":
                margins[0]["cover"][0][2] = "9"
            case "positive tail":
                tails[1]["half"][0] = "1e-7"
            case "lowest":
                profiles[0]["lowest"] = "0.9"
            case "Fourier origin":
                bad["fourier_origin"] = "0.6"
            case "near sine":
                bad["near_sine"] = "100"
            case "valid but false inverse":
                bad["finite"]["plus"] = "16.155"
            case "inflated leaf":
                profiles[-1]["cover"][-1]["lower"] = "9e9"
        yield fault, bad


class AuditTests(unittest.TestCase):
    def test_certificates(self):
        for bits in (224, 320):
            path = Path(__file__).with_name(f"shifted{bits}.json")
            record = json.loads(path.read_bytes())
            with self.subTest(bits=bits, case="original"):
                self.assertEqual(record["bits"], bits)
                check_record(record)
            count = 0
            for fault, bad in corruptions(record):
                count += 1
                with self.subTest(bits=bits, case=fault):
                    with self.assertRaises(AssertionError):
                        # Test the mathematical/structural checks before any digest.
                        check_estimates(bad)
            self.assertEqual(count,40)
            print(bits, "bits:", count, "mutations rejected before digest verification")

    def test_release_identity(self):
        for bits in (224,320):
            record=json.loads(Path(__file__).with_name(f"shifted{bits}.json").read_bytes())
            # A rational with the same value checks file identity separately
            # from the numerical tests. No recorded inequality has changed.
            self.assertEqual(record["profiles"][0]["cover"][0]["a"],"1/1000")
            record["profiles"][0]["cover"][0]["a"]="2/2000"
            check_estimates(record)
            with self.assertRaisesRegex(AssertionError, "unrecognized record"):
                check_record(record)


if __name__ == "__main__":
    unittest.main()
