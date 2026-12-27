# Jesmanowicz Lean 4 Formalization Package

> **Alignment & Build Status:** Aligned to upstream `github.com/openai/math` at commit
> `0364b3e06d1c3b91010358658966a9ae79491f15` with toolchain **`leanprover/lean4:v4.34.1`**.
> `lean` / `lake` / `elan` are not installed on the authoring machine; use the included
> GitHub Actions workflow (`../.github/workflows/verify.yml`) or Codespaces devcontainer
> (`../.devcontainer/devcontainer.json`) to compile and verify online. See
> `../GITHUB_LEAN_GUIDE.md` for step-by-step instructions.

## Files

- `lean-toolchain` — pins `leanprover/lean4:v4.34.1` (matches `openai/math/lean/lean-toolchain`).
- `lakefile.toml` — pins `openai/math` at SHA `0364b3e06d1c3b91010358658966a9ae79491f15`.
- `verify_axioms.lean` — runs `#check` and `#print axioms` on all 7 key theorems.
- `Jesmanowicz/DegreeSixParam.lean` — parameterized `RateQ`, `AtQ`, `activeQ`, `at_C_small`
  (Extension Lemma A, including `p = 2, m = 2` with explicit `d₂ = -1`, `g₂ = -1/3`), and
  `deficitJ` (Extension Lemma B).
- `Jesmanowicz/FiberParam.lean` — parameterized `Fiber.ValidQ` and `Fiber.expenseQ` for any
  `q > 1`, explicitly preserving `4 ≤ M` for `Fiber.four` and `3 ≤ M` for `Fiber.six`.
- `Jesmanowicz/Reduction.lean` — `primitive_z_eq_one`, `primitive_z_eq_two_s_one_gt`,
  `scaled_beal_core` (directly invoking `OAI.NumberTheory.Beal.conjecture`), and the exact
  `12 + 18 + 6 + 8 + 11 = 55` disjoint partition proven by `decide`.
- `Jesmanowicz/Main.lean` — `theorem jesmanowicz_general` taking an explicit
  `ComputationalCertificates` structure (zero `sorry`, zero `admit`, zero custom `axiom`).

## Why CI Builds Inside `openai/math/lean`

Upstream `openai/math/lean/lakefile.lean` runs `post_update` compatibility patches across
several transitive packages. Staging `Jesmanowicz/` directly inside a checkout of
`openai/math/lean` reuses those exact patches and lock pins cleanly without version conflicts.
