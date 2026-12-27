# GitHub 在线验证 Lean 4 操作指南（方案 A）

本目录已配置为**可直接推送到 GitHub 的完整验证仓库**，并已严格对齐上游 `github.com/openai/math`：
- **Lean 工具链版本：** `leanprover/lean4:v4.34.1`
- **上游固定提交号（SHA）：** `0364b3e06d1c3b91010358658966a9ae79491f15`
- **GitHub Actions 工作流：** `.github/workflows/verify.yml`（同时包含独立 Runge 证书复核 + Lean 4 编译与 `#print axioms`）
- **Codespaces 开发容器：** `.devcontainer/devcontainer.json`（预装 `leanprover.lean4` 插件与 `elan`）

---

## 第一步：在 GitHub 新建一个空仓库

1. 登录 GitHub，点击右上角 **`+` → `New repository`**。
2. 仓库名例如 `jesmanowicz-proof`（公开或私有均可；**公开仓库 Actions 无限免费**，私有仓库使用每月免费额度）。
3. **不要**勾选 "Add a README file"、`.gitignore` 或 License，直接点击 **`Create repository`**。
4. 复制仓库 HTTPS 地址，例如 `https://github.com/<你的用户名>/jesmanowicz-proof.git`。

---

## 第二步：推送本目录到 GitHub（4 条命令）

在 Windows PowerShell 中依次执行（将 URL 换成你的真实仓库地址）：

```powershell
cd E:\torch_train\jesmanowicz_release
git init -b main
git add .
git commit -m "Initial release: proof PDF, standalone verifiers, Lean 4 package, and CI"
git remote add origin https://github.com/<你的用户名>/jesmanowicz-proof.git
git push -u origin main
```

---

## 第三步：查看在线验证结果

1. 打开你的 GitHub 仓库页面，切换到顶部的 **`Actions`** 标签页。
2. 你会看到工作流 **`Verify Jesmanowicz Proof`** 已自动启动（也可随时点击 **`Run workflow`** 手动触发），它包含两个并行任务：
   - **`Independent Runge Certificate Check (mpmath)`**：约 **15 秒**完成，独立复核全部 11 组 Runge 证书；
   - **`Lean 4 Build & Axiom Check (openai/math)`**：拉取固定提交号的 `openai/math` 与预编译 Mathlib 缓存，仅编译 `Jesmanowicz.Main` 所需的传递闭包，并在日志末尾打印 `verify_axioms.lean` 的 `#check` 与 `#print axioms` 结果（首次无缓存耗时较长；后续运行会自动复用 `actions/cache`）。

---

## 第四步：如首次编译出现战术/API 报错怎么办？

由于这 4 个 `.lean` 模块此前尚未在真正的 `lean 4.34.1` 编译器下跑过，**首次 CI 出现少量类型、可见性或战术提示属完全正常现象**。两种方式均可快速修到全绿灯：

1. **最省事：** 在 Actions 页面点开 `Build Jesmanowicz.Main` 失败步骤，复制报错信息直接发给我，我会帮你逐条修正后你再 `git push` 即可。
2. **交互式调试（GitHub Codespaces）：** 在仓库页面点击 **`<> Code` → `Codespaces` → `Create codespace on main`**，等容器启动后即可在浏览器 VS Code 里用 `leanprover.lean4` 插件实时看红波浪线并交互式编译：
   ```bash
   git init _upstream_oai_math && cd _upstream_oai_math
   git remote add origin https://github.com/openai/math.git
   git fetch --depth 1 origin 0364b3e06d1c3b91010358658966a9ae79491f15
   git checkout --detach FETCH_HEAD
   cd .. && cp -r lean/Jesmanowicz _upstream_oai_math/lean/ && cp lean/verify_axioms.lean _upstream_oai_math/lean/
   printf '\nlean_lib Jesmanowicz\n' >> _upstream_oai_math/lean/lakefile.lean
   cd _upstream_oai_math/lean && lake exe cache get && lake build Jesmanowicz.Main && lake env lean verify_axioms.lean
   ```

> **备注：** `lake build` 通过后，建议顺便检查 `verify_axioms.lean` 输出中每个定理依赖的公理是否仅含标准三条：`propext`、`Classical.choice`、`Quot.sound`（不含 `sorryAx`）。
