import AriaAirlock.Theorems

-- 故意の違反1: K_extra = 100 は 256 境界を満たさない（必ず FAIL になる）
theorem bad_unaligned_k_extra : AriaAirlock.isAligned (10240 + 100) 256 := by
  simp [AriaAirlock.isAligned]

-- 故意の違反2: 共有 KV 生成層 (< 24) である第 20 層へ Airlock を配置（必ず FAIL になる）
theorem bad_kv_polluting_layer : AriaAirlock.isKvSafeConfig 24 [20, 29, 35, 41] := by
  intro l hl
  simp at hl
  rcases hl with rfl | rfl | rfl | rfl <;> omega
