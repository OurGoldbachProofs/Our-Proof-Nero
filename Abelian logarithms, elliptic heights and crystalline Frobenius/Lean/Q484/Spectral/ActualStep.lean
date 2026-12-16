import Q484.Spectral.WireMain
import Q484.Spectral.RestrictionCost

namespace Q484.Spectral
open Real
open scoped Classical

variable {C H : Type} [Fintype C] [Fintype H]

instance correctionTargetFinite : ∀ i, Fintype (correctionTarget C H i)
  | (false,false) => inferInstanceAs (Fintype C)
  | (false,true) => inferInstanceAs (Fintype H)
  | (true,false) => inferInstanceAs (Fintype (Bool × H))
  | (true,true) => inferInstanceAs (Fintype C)

abbrev FourTensor (e : Bool × Bool → Type) := ((i : Bool × Bool) → e i) → ℂ

/-- A repeated block plus two arbitrary bit corrections. -/
noncomputable def actualStep (L : Bool → Matrix H H ℂ) (A B : Matrix (C × H) (C × H) ℂ) :
    FourTensor (correctionTarget C H) := fun x =>
  wireEnd (x (true,true)) (x (false,false)) *
    L (x (true,false)).1 (x (true,false)).2 (x (false,true)) +
  (if (x (true,false)).1 then A else B)
    (x (true,true),(x (true,false)).2) (x (false,false),x (false,true))

theorem actualStepCost (L : Bool → Matrix H H ℂ) (A B : Matrix (C × H) (C × H) ℂ)
    (φ : FourTensor (correctionTarget C H) → ℝ)
    (ψ : FourTensor (fun i => Bool × correctionTarget C H i) → ℝ)
    (σ : FourTensor (mainSource C H) → ℝ)
    (τ : ∀ r : ℕ, FourTensor (correctionSource C (Fin r)) → ℝ)
    (mono : ∀ (M : ∀ i, Matrix (correctionTarget C H i) (Bool × correctionTarget C H i) ℂ) T,
      φ (contractSites M T) ≤ ψ T)
    (add : ∀ T, ψ (blockTensor T) = ∑ j, φ (T j))
    (left : ∀ (M : ∀ i, Matrix (correctionTarget C H i) (mainSource C H i) ℂ) T,
      φ (contractSites M T) ≤ σ T)
    (right : ∀ r (M : ∀ i, Matrix (correctionTarget C H i) (correctionSource C (Fin r) i) ℂ) T,
      φ (contractSites M T) ≤ τ r T)
    (a U ℓ u c h : ℝ)
    (hU : 4 ≤ U) (hl : (U ^ 4)⁻¹ ≤ ℓ) (hu : u ≤ ℓ)
    (hd : ℓ - u ≤ 2 * (U ^ 20)⁻¹) (hc : c ≤ U)
    (ha : 0 < a) (hscale : a ≤ 2 * ℓ)
    (hm : σ mainWires ≤ exp ((u*c+ℓ*h)*log 2/a))
    (hr : ∀ r ≤ A.rank + B.rank, τ r correctionWires ≤
      exp ((ℓ*(1+c+h-500*(log U/log 2))+2*(U^20)⁻¹*c)*log 2/a)) :
    φ (actualStep L A B) ≤ exp ((u*c+ℓ*h+ℓ*(U^100)⁻¹)*log 2/a) := by
  obtain ⟨r, hRank, M, eq⟩ := correctionWire_restriction A B
  have bound := restrictionCost (mainMaps C L) M mainWires correctionWires φ ψ σ (τ r)
    mono add left (right r) a U ℓ u c h hU hl hu hd hc ha hscale hm (hr r hRank)
  rw [mainWire_restriction, eq] at bound
  exact bound

end Q484.Spectral
