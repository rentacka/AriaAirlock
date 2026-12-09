/-
  AriaAirlock: Formal Verification of Hermetic GeGLU Airlock (v2.0)
  Zero external dependencies (Lean 4.36.0 standard library only).
-/

namespace AriaAirlock

-- ============================================================================
-- 1. RMSNorm ノルム結合漏洩定理 (Pythagorean Norm Inflation)
-- ============================================================================

def vecAdd : List Int → List Int → List Int
  | x :: xs, y :: ys => (x + y) :: vecAdd xs ys
  | _, _ => []

def dot : List Int → List Int → Int
  | x :: xs, y :: ys => x * y + dot xs ys
  | _, _ => 0

def normSq (v : List Int) : Int := dot v v

private theorem sq_add_int (x y : Int) :
    (x + y) * (x + y) = x * x + y * y + 2 * (x * y) := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm y x]
  omega

theorem dot_vecAdd_self (h delta : List Int) (hlen : h.length = delta.length) :
    normSq (vecAdd h delta) = normSq h + normSq delta + 2 * dot h delta := by
  match h, delta with
  | [], [] =>
    simp [normSq, vecAdd, dot]
  | [], _ :: _ =>
    simp at hlen
  | _ :: _, [] =>
    simp at hlen
  | x :: xs, y :: ys =>
    simp only [List.length] at hlen
    have ih := dot_vecAdd_self xs ys (by omega)
    simp only [normSq, vecAdd, dot] at ih ⊢
    have hsq := sq_add_int x y
    omega

theorem orthogonal_norm_inflation (h delta : List Int)
    (hlen : h.length = delta.length)
    (h_orth : dot h delta = 0) :
    normSq (vecAdd h delta) = normSq h + normSq delta := by
  have h1 := dot_vecAdd_self h delta hlen
  omega

theorem orthogonal_nonzero_strict_inflation (h delta : List Int)
    (hlen : h.length = delta.length)
    (h_orth : dot h delta = 0) (h_nz : 0 < normSq delta) :
    normSq h < normSq (vecAdd h delta) := by
  have h1 := orthogonal_norm_inflation h delta hlen h_orth
  omega

-- ============================================================================
-- 2. GeGLU デッドゾーン完全防音定理 (Hermetic Zero-Crosstalk)
-- ============================================================================

def zeroVec : Nat → List Int
  | 0 => []
  | n + 1 => 0 :: zeroVec n

def gegluCoord (gateAct upVal downCol : List Int) : Int :=
  match gateAct, upVal, downCol with
  | g :: gs, u :: us, w :: ws => g * u * w + gegluCoord gs us ws
  | _, _, _ => 0

def gegluDelta (gateAct upVal : List Int) (downRows : List (List Int)) : List Int :=
  downRows.map (fun col => gegluCoord gateAct upVal col)

theorem gegluCoord_eq_zero_of_all_zero (gateAct upVal downCol : List Int)
    (h_dead : ∀ g ∈ gateAct, g = 0) :
    gegluCoord gateAct upVal downCol = 0 := by
  match gateAct, upVal, downCol with
  | [], _, _ => simp [gegluCoord]
  | _ :: _, [], _ => simp [gegluCoord]
  | _ :: _, _ :: _, [] => simp [gegluCoord]
  | g :: gs, u :: us, w :: ws =>
    have hg : g = 0 := h_dead g (by simp)
    have hgs : ∀ x ∈ gs, x = 0 := fun x hx => h_dead x (by simp [hx])
    have ih := gegluCoord_eq_zero_of_all_zero gs us ws hgs
    simp [gegluCoord, hg, ih]

theorem vecAdd_all_zero_right (h delta : List Int)
    (hlen : h.length = delta.length) (hzero : ∀ d ∈ delta, d = 0) :
    vecAdd h delta = h := by
  match h, delta with
  | [], [] => simp [vecAdd]
  | x :: xs, d :: ds =>
    have hd : d = 0 := hzero d (by simp)
    have hds : ∀ z ∈ ds, z = 0 := fun z hz => hzero z (by simp [hz])
    simp only [List.length] at hlen
    have ih := vecAdd_all_zero_right xs ds (by omega) hds
    simp [vecAdd, hd, ih]

theorem hermetic_geglu_zero_crosstalk {α : Type}
    (normFn : List Int → α)
    (h gateAct upVal : List Int) (downRows : List (List Int))
    (hdim : h.length = downRows.length)
    (h_dead : ∀ g ∈ gateAct, g = 0) :
    normFn (vecAdd h (gegluDelta gateAct upVal downRows)) = normFn h := by
  have hdelta_len : (gegluDelta gateAct upVal downRows).length = downRows.length := by
    simp [gegluDelta]
  have hdelta_zero : ∀ d ∈ gegluDelta gateAct upVal downRows, d = 0 := by
    intro d hd
    simp [gegluDelta] at hd
    rcases hd with ⟨col, _, rfl⟩
    exact gegluCoord_eq_zero_of_all_zero gateAct upVal col h_dead
  have hvec : vecAdd h (gegluDelta gateAct upVal downRows) = h :=
    vecAdd_all_zero_right h (gegluDelta gateAct upVal downRows) (by omega) hdelta_zero
  rw [hvec]

-- ============================================================================
-- 3. QK_K = 256 ＆ QK8_1 = 32 量子化スーパーブロック境界整合・無損失スプライス定理
-- ============================================================================

def isAligned (n blockSize : Nat) : Prop := n % blockSize = 0

theorem lossless_splice_alignment (nBase kExtra : Nat)
    (hBase : isAligned nBase 256) (hExtra : isAligned kExtra 256) :
    isAligned (nBase + kExtra) 256 ∧ isAligned (nBase + kExtra) 32 := by
  simp only [isAligned] at hBase hExtra ⊢
  omega

theorem base_block_index_preserved (idx nBase : Nat) (h : idx < nBase) :
    idx < nBase ∧ idx / 256 < (nBase + 255) / 256 := by
  omega

theorem gemma4_e4b_v8_layout_valid :
    let nBase := 10240
    let kExtra := 512
    let c1 := 192
    let c2 := 192
    let c3 := 128
    isAligned nBase 256 ∧
    isAligned kExtra 256 ∧
    isAligned c1 32 ∧
    isAligned c2 32 ∧
    isAligned c3 32 ∧
    c1 + c2 + c3 = kExtra := by
  simp [isAligned]

-- ============================================================================
-- 4. 共有 KV 非汚染定理 (Shared-KV Layer Isolation)
-- ============================================================================

def isKvSafeConfig (lKv : Nat) (airlockLayers : List Nat) : Prop :=
  ∀ l ∈ airlockLayers, lKv ≤ l

theorem kv_gen_layer_unmodified (lKv l : Nat) (airlockLayers : List Nat)
    (hSafe : isKvSafeConfig lKv airlockLayers) (hGen : l < lKv) :
    l ∉ airlockLayers := by
  intro hIn
  have hGe := hSafe l hIn
  omega

def runPrefixLayers {S : Type} (step : Nat → S → S) : Nat → S → S
  | 0, s => s
  | n + 1, s => step n (runPrefixLayers step n s)

theorem shared_kv_prefix_invariant {S : Type}
    (baseStep airlockStep : Nat → S → S)
    (lKv : Nat) (airlockLayers : List Nat)
    (hSafe : isKvSafeConfig lKv airlockLayers)
    (hSame : ∀ l s, l ∉ airlockLayers → airlockStep l s = baseStep l s)
    (k : Nat) (hk : k ≤ lKv) (s0 : S) :
    runPrefixLayers airlockStep k s0 = runPrefixLayers baseStep k s0 := by
  induction k with
  | zero => simp [runPrefixLayers]
  | succ m ih =>
    have hm_le : m ≤ lKv := by omega
    have hm_lt : m < lKv := by omega
    have h_not_in := kv_gen_layer_unmodified lKv m airlockLayers hSafe hm_lt
    simp only [runPrefixLayers]
    rw [ih hm_le]
    exact hSame m (runPrefixLayers baseStep m s0) h_not_in

theorem gemma4_e4b_layers_kv_safe :
    isKvSafeConfig 24 [29, 35, 41] := by
  intro l hl
  simp at hl
  rcases hl with rfl | rfl | rfl <;> omega

end AriaAirlock

-- 公理監査（sorryAx が混入していないことを機械検証）
#print axioms AriaAirlock.orthogonal_norm_inflation
#print axioms AriaAirlock.orthogonal_nonzero_strict_inflation
#print axioms AriaAirlock.hermetic_geglu_zero_crosstalk
#print axioms AriaAirlock.lossless_splice_alignment
#print axioms AriaAirlock.gemma4_e4b_v8_layout_valid
#print axioms AriaAirlock.shared_kv_prefix_invariant
#print axioms AriaAirlock.gemma4_e4b_layers_kv_safe
