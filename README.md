# AriaAirlock

[![Lean 4 CI](https://github.com/rentacka/AriaAirlock/actions/workflows/lean_ci.yml/badge.svg)](https://github.com/rentacka/AriaAirlock/actions/workflows/lean_ci.yml)

**Formal Verification of Hermetic GeGLU Airlock (v2.0) in Lean 4**  
（`Hermetic GeGLU Airlock` 防音室アーキテクチャの 4 大コア数理定理を Lean 4 で形式証明した、外部依存ゼロ・`sorryAx` ゼロの軽量パッケージ）

- **Lean Toolchain**: `leanprover/lean4:v4.36.0`
- **Dependencies**: None (Pure Lean 4 standard library only, zero Mathlib dependency)
- **Axiom Audit**: Zero `sorryAx` (verified via `#print axioms` on all exported theorems)

---

## Core Theorems / 証明済み 4 大コア定理

| # | Theorem(s) | English Summary | 日本語解説 |
| :-: | :--- | :--- | :--- |
| **1** | `orthogonal_norm_inflation`<br>`orthogonal_nonzero_strict_inflation` | **Pythagorean Norm Inflation**: Even when $\langle h, \Delta \rangle = 0$, any nonzero $\Delta$ strictly increases $\|h + \Delta\|_2^2$, causing RMSNorm denominator scaling crosstalk. | **RMSNorm ノルム結合漏洩定理**: 線形直交でも非零摂動があれば二乗ノルムが厳密増大し、RMSNorm 分母増大による既存座標減衰（クロストーク）が不可避であることを証明。 |
| **2** | `hermetic_geglu_zero_crosstalk` | **Hermetic Zero-Crosstalk**: When all added GeGLU gate activations lie in the dead zone ($= 0$), any normalization layer output is strictly identical to the base model. | **GeGLU デッドゾーン完全防音定理**: 全増設ゲート活性がデッドゾーン（`0`）にあれば、任意の正規化層出力がベースと厳密一致（クロストーク `0`）となることを証明。 |
| **3** | `lossless_splice_alignment`<br>`gemma4_e4b_v8_layout_valid` | **Quantization Superblock Alignment**: Proves `QK_K = 256` and `QK8_1 = 32` block alignment preservation and validates the Gemma-4 E4B `10240 + 512` (`[192, 192, 128]`) layout. | **`QK_K=256` ＆ `QK8_1=32` 境界整合定理**: 既存ブロック番号不変・無損失スプライス条件、および Gemma-4 E4B 標準配置（`10240 + 512`, `[192, 192, 128]`）の整合性を証明。 |
| **4** | `shared_kv_prefix_invariant`<br>`gemma4_e4b_layers_kv_safe` | **Shared-KV Layer Isolation**: Proves that placing Airlock chambers strictly in post-KV layers (`l >= 24`, e.g. `[29, 35, 41]`) keeps all KV-generating layers (`0..23`) bit-identical to the base model. | **共有 KV 非汚染定理**: 第 24 層以降（`[29, 35, 41]`）にのみ配置すれば、先頭 24 層の KV 生成状態がベースモデルと厳密に等しいことを層帰納法で証明。 |

---

## Quick Start / ビルド＆検証手順

```bash
# 1. Build and verify all theorems + axiom audit (~0.5s)
lake build

# 2. Negative counterexample test (must fail with non-zero exit code)
lake env lean AriaAirlock_NegTest.lean
```

### Use as a Dependency (`lakefile.toml`)

```toml
[[require]]
name = "AriaAirlock"
git = "https://github.com/rentacka/AriaAirlock"
rev = "main"
```

---

## Authors / 著者

- **Moneykoikoi** ([@rentacka](https://github.com/rentacka))
- **Aria (Gemini)** — AI Research & Formal Verification Partner

---

## License

MIT License. See [`LICENSE`](./LICENSE).
