import Q484.Tensor.UniformFiberCost
import Q484.Tensor.UniformTile
namespace Q484.General
open Q484.Tensor Q484.Smooth Q484.Compression
open scoped Classical
set_option exponentiation.threshold 1100
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

theorem resolved_padding {σ Y X : Type} [Fintype σ] [DecidableEq σ] [Fintype Y] [Fintype X]
    {j dim m n₀ N d₀ c₀ U r r₁ : ℕ} [NeZero N] (full : Finset σ)
    (q : Fin n₀ → ℕ) [∀ i, NeZero (N*q i)] (x R L : ℝ) (terms : ℕ)
    (hfactor : c₀*(d₀*N^n₀) = N^dim) (hsel : m = dim*full.card)
    (hU : 2 ≤ U) (hr : 0 < r) (hn : j*(3*2^j) ≤ U) (hR : 0 < R)
    (hrL : (r:ℝ) ≤ 2*Real.exp L) :
    let V := U*((waveIndices x).card+1)
    let A := (↥full → AddChar (faceBox (fun i => N*q i)) ℂ) × (↥full → Fin c₀)
    let I := ↥full → Fin (tileRows d₀ (∏ i,q i))
    let a := uniformActive (N^m) r V
    let gap := Fintype.card ((Y × Fin a) × Fin r) - Fintype.card ((Y × A) × I)
    let fee := ⌊(Fintype.card X:ℝ) / R^3⌋₊
    let charge := j * (3 * 2^j) * (terms * fee + (terms * fee + gap))
    (∏ i,q i)*full.card*2*V^1000 ≤ d₀ → r*V^1000 ≤ N^m →
    2*Real.exp L*(V:ℝ)^1000 ≤ Fintype.card I →
    Fintype.card X = N^m*Fintype.card Y →
    a*r*Fintype.card Y ≤ 2^U →
    r₁ ≤ Fintype.card X/(2*U^500) →
    (((waveIndices x).card*(j*(3*2^j))*terms*(8*U^500) : ℕ):ℝ) ≤ R^3 →
    Fintype.card A * ((Fintype.card I + r - 1) / r) ≤ a ∧ charge ≤ 2^(U^2) ∧
      ((r₁ + (waveIndices x).card * charge : ℕ) : ℝ) ≤
        (Fintype.card (Fin a):ℝ)*Fintype.card (Fin r)*Fintype.card Y*((U:ℝ)^500)⁻¹ := by
  intro V A I a gap fee charge htile hs hi hx hsize hr₁ hscale
  have hV : U ≤ V := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  obtain ⟨hS,hvol⟩ := uniformTile (Λ := Unit) (m₂ := N^dim) (c₀ := c₀) (d₀ := d₀)
    (N₁ := N) (baseDim := dim) full q (by simp [mul_assoc,hfactor]) (by simp)
    hsel (hU.trans hV) htile
  have hi' : r*V^1000 ≤ Fintype.card I := by
    exact_mod_cast (mul_le_mul_of_nonneg_right hrL (by positivity : 0 ≤ (V:ℝ)^1000)).trans hi
  have hfloor : (fee:ℝ)*R^3 ≤ Fintype.card X :=
    (le_div_iff₀ (by positivity : 0<R^3)).mp (Nat.floor_le (by positivity))
  have hu : 0 < U := lt_of_lt_of_le (by decide : 0 < 2) hU
  have hf : (waveIndices x).card*(j*(3*2^j))*(terms*fee) ≤ Fintype.card X/(8*U^500) := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    calc
      _ = fee * ((waveIndices x).card*(j*(3*2^j))*terms*(8*U^500)) := by ring
      _ ≤ _ := by exact_mod_cast (mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg fee)).trans hfloor
  have he : (waveIndices x).card*(j*(3*2^j))*(terms*fee) ≤ Fintype.card X/(4*U^500) :=
    hf.trans (Nat.div_le_div_left (Nat.mul_le_mul_right _ (show 4 ≤ 8 by decide)) (by positivity))
  exact uniform_fiber_cost (A:=A) (I:=I) (Y:=Y) x hU hV hr hs hi' hx hS hvol hsize
    (uniformExtra_scale _ hU hn) hr₁ he hf
end Q484.General
