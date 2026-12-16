

import Q484.Perimeter.Scalar
import Q484.Spectral.HalfPerimeter

namespace Q484.Perimeter.Scalar
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜]
open Real
open Q484.Spectral (cartesianLength)
open scoped Classical

noncomputable section

variable {S : Type} [Fintype S]

def discardMatrix (I J : Set S) (h : I ⊆ J) (i : S) :
    Matrix (i ∈ I → Fin 2) (i ∈ J → Fin 2) 𝕜 :=
  fun x y => if ∀ hi : i ∈ I, x hi = y (h hi) then 1 else 0

/-- On forgotten legs the matrix sums all entries. A retained leg fixes
the common index, so exactly one extension can contribute. -/
theorem discard_fullDiagonal [DecidableEq S] (I J : Set S) (h : I ⊆ J) (hn : I.Nonempty) :
    contractSites (discardMatrix (𝕜 := 𝕜) I J h) (fullDiagonal J (Fin 2)) =
      fullDiagonal I (Fin 2) := by
  obtain ⟨k,hk⟩ := hn
  funext x
  unfold contractSites
  rw [Finset.sum_eq_single (fun _ _ => x k hk)]
  · have hj : fullDiagonal (𝕜 := 𝕜) J (Fin 2) (fun _ _ => x k hk) = 1 :=
      ite_eq_left ⟨x k hk, fun _ _ => rfl⟩
    rw [hj, mul_one]
    by_cases hx : ∃ a : Fin 2, ∀ i (hi : i ∈ I), x i hi = a
    · rw [fullDiagonal, if_pos hx]
      obtain ⟨a,ha⟩ := hx
      exact Finset.prod_eq_one fun i _ =>
        ite_eq_left (fun hi => (ha i hi).trans (ha k hk).symm)
    · rw [fullDiagonal, if_neg hx]
      obtain ⟨i,hi⟩ := not_forall.mp (fun h' => hx ⟨x k hk,h'⟩ :
        ¬ ∀ i (hi : i ∈ I), x i hi = x k hk)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  · intro y _ hy
    by_cases hj : ∃ a : Fin 2, ∀ i (hi : i ∈ J), y i hi = a
    · obtain ⟨a,ha⟩ := hj
      have hn : ¬ ∀ hi : k ∈ I, x k hi = y k (h hi) := by
        intro he
        apply hy
        funext i hi
        exact (ha i hi).trans ((he hk).trans (ha k (h hk))).symm
      rw [Finset.prod_eq_zero (Finset.mem_univ k) (by unfold discardMatrix; exact if_neg hn), zero_mul]
    · rw [fullDiagonal, if_neg hj, mul_zero]
  · simp

variable {Δ : Set (ℝ × ℝ) → ℝ} (G : WholePlane 𝕜 Δ) (diag : G.diagonals)
include diag

theorem price_image_mono [DecidableEq S] (p : S → ℝ × ℝ) (hp : Function.Injective p)
    (ap : 0 < Δ (Set.range p)) {I J : Set S} (hn : I.Nonempty) (h : I ⊆ J) :
    Δ (p '' I) ≤ Δ (p '' J) := by
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have law (K : Set S) (hk : K.Nonempty) := diag S p hp ap K hk (Fin 2)
  simp only [Fintype.card_fin, Nat.cast_ofNat, div_self hlog.ne', mul_one] at law
  have hv := (G.atSites S p hp ap).mono _ _ (discardMatrix I J h) (fullDiagonal J (Fin 2))
  rw [discard_fullDiagonal (𝕜 := 𝕜) I J h hn] at hv
  rw [← law I hn, ← law J (hn.mono h)]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (log_le_log
      (fullDiagonal_positive (G.atSites S p hp ap) I (Fin 2)) hv) hlog.le) ap.le

variable (pos : ∀ t : Set (ℝ × ℝ), t.Finite → t.Nontrivial → 0 < Δ t)
include pos

theorem price_mono {s t : Set (ℝ × ℝ)} (ht : t.Finite) (ns : s.Nonempty)
    (hst : s ⊆ t) : Δ s ≤ Δ t := by
  by_cases he : t ⊆ s
  · exact le_of_eq (congrArg Δ (Set.Subset.antisymm hst he))
  obtain ⟨x,hx⟩ := ns
  have hex : ∃ y ∈ t, y ∉ s := by
    by_contra h
    apply he
    intro y hy
    by_contra hn
    exact h ⟨y,hy,hn⟩
  obtain ⟨y,hy,hy'⟩ := hex
  have hp : 0 < Δ t := pos t ht ⟨x,hst hx,y,hy,fun e => hy' (e ▸ hx)⟩
  letI := ht.fintype
  have hr : Set.range (Subtype.val : t → ℝ × ℝ) = t := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      exact i.property
    · intro hz
      exact ⟨⟨z,hz⟩,rfl⟩
  have hi : (Subtype.val : t → ℝ × ℝ) '' (Subtype.val ⁻¹' s : Set t) = s := by
    ext z
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact hi
    · intro hz
      exact ⟨⟨z,hst hz⟩,hz,rfl⟩
  have hm := price_image_mono G diag (Subtype.val : t → ℝ × ℝ) Subtype.val_injective
    (by rwa [hr]) (I := Subtype.val ⁻¹' s) ⟨⟨x,hst hx⟩,hx⟩ (Set.subset_univ _)
  rwa [hi, Set.image_univ, hr] at hm

theorem price_mono_empty (empty : ∀ t, t.Finite → Δ ∅ ≤ Δ t)
    {s t : Set (ℝ × ℝ)} (_hs : s.Finite) (ht : t.Finite) (hst : s ⊆ t) : Δ s ≤ Δ t := by
  rcases s.eq_empty_or_nonempty with rfl | hn
  · exact empty t ht
  · exact price_mono G diag pos ht hn hst

end
end Q484.Perimeter.Scalar




