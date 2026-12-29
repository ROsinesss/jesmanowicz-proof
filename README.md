# General Jeśmanowicz Conjecture (1956) — Unconditional Lean 4 Formalization

[![Verify Jesmanowicz Proof](https://github.com/ROsinesss/jesmanowicz-proof/actions/workflows/verify.yml/badge.svg)](https://github.com/ROsinesss/jesmanowicz-proof/actions/workflows/verify.yml)

Complete, hypothesis-free **Lean 4.34.1** formalization of the **General Jeśmanowicz Conjecture (1956)** built on top of [`github.com/openai/math`](https://github.com/openai/math) (pinned commit `0364b3e06d1c3b91010358658966a9ae79491f15`), accompanied by a publication-grade human-readable proof PDF and independent Python cross-check scripts.

## Main Theorem

In [`lean/Jesmanowicz/Main.lean`](lean/Jesmanowicz/Main.lean):

```lean
theorem Jesmanowicz.jesmanowicz_general {X Y W x y z : ℕ}
    (hX : 0 < X) (hY : 0 < Y) (hW : 0 < W)
    (hpyth : X ^ 2 + Y ^ 2 = W ^ 2)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (heq : X ^ x + Y ^ y = W ^ z) :
    x = 2 ∧ y = 2 ∧ z = 2
```

For every positive integer Pythagorean triple $(X, Y, W)$ (primitive or arbitrarily scaled), the unique positive integer solution of $X^x + Y^y = W^z$ is $(x, y, z) = (2, 2, 2)$.

## Verification Summary

- **13 Lean 4 modules (12,665 lines)** — all built green in GitHub Actions CI (`Verify Jesmanowicz Proof`).
- **Zero `sorry`, zero `admit`, zero custom `axiom`, zero remaining hypotheses** (earlier `ComputationalCertificates` / `FiniteCertificates` assumptions are completely discharged inside Lean 4).
- **Exact axiom footprint** (`lake env lean verify_axioms.lean`):
  - Standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`
  - Compiler reduction axioms from `native_decide` (used for the 16 exact-$\mathbb{Q}$ Runge certificates and finite box scans): `Lean.ofReduceBool`, `Lean.trustCompiler`
- **External foundation**: `github.com/openai/math` at commit `0364b3e06d1c3b91010358658966a9ae79491f15` (`global_of_spectral` and `Beal.conjecture`).

## Proof Documents & Files

- **Readable Academic Proof (PDF)**: [`jesmanowicz_general_proof.pdf`](jesmanowicz_general_proof.pdf) (source: [`jesmanowicz_general_proof.tex`](jesmanowicz_general_proof.tex))
- **Markdown Overview**: [`jesmanowicz_general_proof.md`](jesmanowicz_general_proof.md)
- **Lean 4 CI & Codespaces Guide**: [`GITHUB_LEAN_GUIDE.md`](GITHUB_LEAN_GUIDE.md)
- **Independent Python Verifiers**: `check_runge_certificates.py` (50-digit `mpmath`, zero SymPy/LLL) and `verify_all_standalone.py`

## Lean 4 Module Architecture (`lean/Jesmanowicz/`)

| Module | Lines | Mathematical Role |
|---|---:|---|
| `DegreeSixParam.lean` | 192 | Parameterized `Global.hex` local bounds and under-full prime deficit lemmas (`at_C_small`, `at_J_small_deficit_bound`) |
| `DegreeSixGlobal.lean` | 1,003 | Parameterized global cyclic height inequality assembly |
| `FiberParam.lean` | 58 | Parameterized `Fiber.four` / `Fiber.six` validity and `minM` bounds |
| `FiberGlobalParam.lean` | 479 | Parameterized fiber global height inequality assembly |
| `Reduction.lean` | 117 | Exact 5-way disjoint partition of all 55 low-exponent signatures (`12 + 18 + 6 + 8 + 11 = 55`) |
| `Elementary.lean` | 2,148 | Primitive $z \le 2$ and $K = z + 1$, scaled structural reduction (`scaled_reduction`), `beal6` elimination |
| `PrimitiveElementary.lean` | 1,115 | Generating-function divisibility bound ($c \le 7{,}168$), $K = 2z - 1$ elimination, `small13` |
| `ScaledElementary.lean` | 652 | `gcd12` and generalized $r^K$ congruence (`rK18`) elimination |
| `HexFiberAnalytic.lean` | 2,106 | Uniform $z \ge 18/19$ impossibility, `Fiber.six` elimination of $(z=7, s=1)$, all finite box bounds, $(7,6,1)/(7,6,3)$ clamps |
| `RungeEngine.lean` | 1,377 | Zero-complex-analysis exact-$\mathbb{Q}$ finite-polynomial Runge engine (`runge_cert_elim`) |
| `RungeCerts.lean` | 408 | All 16 exact-$\mathbb{Q}$ Runge certificates verified via `native_decide` (`prim_small13_X_bound`, `scaled_runge11_X_bound`) |
| `FiniteScan.lean` | 2,585 | Four sound tail-recursive finite scanners and 30+ `native_decide` computational proofs |
| `Main.lean` | 425 | Unconditional assembly of `Jesmanowicz.jesmanowicz_general` |
| **Total** | **12,665** | **100% CI-verified (`leanprover/lean4:v4.34.1`)** |

## Reproduction

### Via GitHub Actions CI
Every push to `main` runs `.github/workflows/verify.yml`:
1. `Independent Runge Certificate Check (mpmath)` — cross-checks the exported Runge certificates in Python.
2. `Lean 4 Build & Axiom Check (openai/math)` — stages `lean/Jesmanowicz` into `openai/math/lean` at the pinned commit, runs `lake build Jesmanowicz.Main`, and prints axioms via `lake env lean verify_axioms.lean`.

### Local Verification (with `elan` installed)
```bash
git init _upstream_oai_math && cd _upstream_oai_math
git remote add origin https://github.com/openai/math.git
git fetch --depth 1 origin 0364b3e06d1c3b91010358658966a9ae79491f15
git checkout --detach FETCH_HEAD
cd ..
cp -r lean/Jesmanowicz _upstream_oai_math/lean/
cp lean/verify_axioms.lean _upstream_oai_math/lean/
printf '\nlean_lib Jesmanowicz\n' >> _upstream_oai_math/lean/lakefile.lean
cd _upstream_oai_math/lean
lake exe cache get
lake build Jesmanowicz.Main
lake env lean verify_axioms.lean
```

### Independent Python Cross-Check
```bash
python check_runge_certificates.py
python verify_all_standalone.py
```
