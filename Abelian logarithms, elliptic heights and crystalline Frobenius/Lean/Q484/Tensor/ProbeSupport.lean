import Q484.Spectral.RestrictedPlacement
import Q484.Spectral.PlacedOrdinary

namespace Q484.Tensor
open Q484.Spectral Real
open scoped Classical

variable {S : Type} [Fintype S] {Δ : Set (ℝ × ℝ) → ℝ}

theorem probeSupportScale {I : Set S} [Fintype ↥I]
    (P : OrdinarySystem S) (Q : OrdinarySystem ↥I) (a t : ℝ)
    (ha : 0 ≤ a) (ht : 0 ≤ t)
    (h : (a = 0 → t = 0) ∧ ∀ (D : ↥I → Type) [∀ i, Fintype (D i)]
      (V : (∀ i, D i) → ℂ), P.placed Subtype.val D V = Q.value D V ^ (t/a))
    (D : ↥I → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ) :
    a * (log (P.placed Subtype.val D V) / log 2) =
      t * (log (Q.value D V) / log 2) := by
  rcases ha.eq_or_lt with hz | ha'
  · rw [h.1 hz.symm, ← hz, zero_mul, zero_mul]
  rw [h.2 D V]
  rcases ht.eq_or_lt with hz | ht'
  · simp [← hz]
  rcases (Q.nonneg D V).eq_or_lt with hz | hv
  · simp [← hz, Real.zero_rpow (div_pos ht' ha').ne']
  rw [Real.log_rpow hv]
  have hlog : 0 < log 2 := Real.log_pos (by norm_num)
  field_simp

variable (G : WholePlane Δ) (I : Set S) [Fintype ↥I]
  [Fintype ↥(Set.range (Subtype.val : ↥I → S))]
  (q : S → ℝ × ℝ) (hq : Function.Injective q)

noncomputable def probeSupportSystem
    (ap : 0 < Δ (Set.range (fun x : ↥(Set.range (Subtype.val : ↥I → S)) => q x.val))) :
    OrdinarySystem ↥I :=
  (G.atSites ↥(Set.range (Subtype.val : ↥I → S)) (fun x => q x.val)
    (hq.comp Subtype.val_injective) ap).placedOrdinary
    (fun i : ↥I => ⟨i.val,i,rfl⟩) (by
      rintro ⟨_,i,rfl⟩
      exact ⟨i,rfl⟩)

theorem probeSupport (G : WholePlane Δ) (law : G.supportLaw) (I : Set S)
    [Fintype ↥I] [Fintype ↥(Set.range (Subtype.val : ↥I → S))]
    (q : S → ℝ × ℝ) (hq : Function.Injective q) (aq : 0 < Δ (Set.range q))
    (ap : 0 < Δ (Set.range (fun x : ↥(Set.range (Subtype.val : ↥I → S)) => q x.val)))
    (D : ↥I → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ) :
    Δ (Set.range q) * (log ((G.atSites S q hq aq).placed Subtype.val D V) / log 2) =
      Δ (Set.range (fun x : ↥(Set.range (Subtype.val : ↥I → S)) => q x.val)) *
        (log ((probeSupportSystem G I q hq ap).value D V) / log 2) := by
  exact probeSupportScale (G.atSites S q hq aq) (probeSupportSystem G I q hq ap)
    _ _ aq.le ap.le ⟨fun h => (aq.ne' h).elim,
      by intro D inst V; exact law S ↥I Subtype.val q hq aq ap D V⟩ D V

end Q484.Tensor
