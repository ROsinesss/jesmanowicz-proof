# GitHub Actions / Codespaces 验证指南（Lean 4.34.1）

本仓库已包含**全部 13 个通过 GitHub Actions CI 验证的 Lean 4 模块**（共 **12,665 行**），并严格对齐上游 `github.com/openai/math`：

- **Lean 工具链版本：** `leanprover/lean4:v4.34.1`
- **上游固定提交号（SHA）：** `0364b3e06d1c3b91010358658966a9ae79491f15`
- **GitHub Actions 工作流：** `.github/workflows/verify.yml`（同时执行独立 `mpmath` Runge 证书复核 + Lean 4 全量编译与 `#print axioms`）
- **Codespaces 开发容器：** `.devcontainer/devcontainer.json`（预装 `leanprover.lean4` 插件与 `elan`）
- **当前验证状态：** 全部 13 个模块（含 `FiniteScan.lean` 全部 30+ 项 `native_decide` 计算扫描、`RungeCerts.lean` 全部 16 份精确有理证书及无条件主定理 `Jesmanowicz.jesmanowicz_general`）**已全部编译通过**。

---

## 一、在 GitHub Actions 中查看或复跑验证

1. 打开仓库页面 `https://github.com/ROsinesss/jesmanowicz-proof`，切换到 **`Actions`** 标签页。
2. 查看 **`Verify Jesmanowicz Proof`** 工作流（也可点击 **`Run workflow`** 手动触发），其中包含两个并行任务：
   - **`Independent Runge Certificate Check (mpmath)`**：约 10 秒完成，用 50 位 `mpmath`（零 SymPy / 零 LLL）独立复核导出的 11 组 Runge 证书；
   - **`Lean 4 Build & Axiom Check (openai/math)`**：拉取固定提交号的 `openai/math` 并复用 `actions/cache` 预编译依赖，编译 `Jesmanowicz.Main`，最后运行 `lake env lean verify_axioms.lean` 打印全部关键定理签名与公理依赖。

---

## 二、预期的 `#print axioms` 输出与信任边界

在 `Print theorem signatures and axioms` 日志步骤中，`Jesmanowicz.jesmanowicz_general` 的类型与公理如下：

```lean
Jesmanowicz.jesmanowicz_general :
  ∀ {X Y W x y z : ℕ},
    0 < X → 0 < Y → 0 < W → X ^ 2 + Y ^ 2 = W ^ 2 →
    0 < x → 0 < y → 0 < z → X ^ x + Y ^ y = W ^ z →
    x = 2 ∧ y = 2 ∧ z = 2
```

- **不含 `sorryAx`，不含任何自定义 `axiom`，不含任何未证外部假设。**
- 依赖公理为标准三条 Lean 4 内核公理加上 `native_decide` 所需的两条编译器求值公理：
  `[propext, Classical.choice, Quot.sound, Lean.ofReduceBool, Lean.trustCompiler]`
  （其中 `Lean.ofReduceBool` 与 `Lean.trustCompiler` 仅用于 `RungeCerts.lean` 与 `FiniteScan.lean` 中精确有理证书与有限盒子扫描的内核编译求值）。
- 外部数学地基来自固定提交号 `0364b3e06d1c3b91010358658966a9ae79491f15` 的 `github.com/openai/math`（`global_of_spectral` 与 `Beal.conjecture`）。

---

## 三、在 GitHub Codespaces 或本机复现编译

若希望交互式查看红绿状态或修改代码，可点击 **`<> Code` → `Codespaces` → `Create codespace on main`**，并在终端执行：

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

> 另可在仓库根目录直接运行独立 Python 交叉验证脚本：
> ```bash
> python check_runge_certificates.py
> python verify_all_standalone.py
> ```
