import Q473Plus.Exact.ProjectedTower
import Q473Plus.Exact.ActionGenerators
open Set Module Filter
namespace Q473Plus.Exact
variable {p : ℕ} [Fact p.Prime] {N : Type} [Fintype N] [DecidableEq N]
    (H : Subgroup (Matrix.GeneralLinearGroup N ℤ_[p]))
local notation "Lat" => LinearMap.range (integralInclusion (p := p) (ι := N))

theorem projected_basis (P : Module.End ℤ_[p] (N → ℚ_[p])) :
    Submodule.map P Lat = Submodule.span ℤ_[p]
      (Set.range fun j => P (integralInclusion (Pi.single j (1 : ℤ_[p])))) := by
  have e : (⊤ : Submodule ℤ_[p] (N → ℤ_[p])) =
      Submodule.span ℤ_[p] (Set.range fun j => Pi.single j 1) := by
    rw [show (fun j : N => Pi.single j (1 : ℤ_[p])) = ⇑(Pi.basisFun ℤ_[p] N) from funext fun j => (Pi.basisFun_apply _ _ _).symm]
    exact (Pi.basisFun ℤ_[p] N).span_eq.symm
  rw [← Submodule.map_top,e,Submodule.map_span,Submodule.map_span,← Set.range_comp,
    ← Set.range_comp]
  rfl

theorem projected_generators [CompactSpace H] {K J : Type}
    (P : Module.End ℤ_[p] (N → ℚ_[p]))
    (comm : ∀ g x, P (rationalTranspose H g x) = rationalTranspose H g (P x))
    (proj : ∀ x, P (P x) = P x)
    (fixes : ∀ g ∈ ⋂ n, closedLevel H n, ∀ x, rationalTranspose H g (P x) = P x)
    (full : IsOpen ((differencesOn (rationalTranspose H) Lat (⋂ n, closedLevel H n) ⊔
      LinearMap.range P : Submodule ℤ_[p] (N → ℚ_[p])) : Set (N → ℚ_[p])))
    (fixed : K → N → ℚ_[p])
    (hf : differencesOn (rationalTranspose H) Lat (⋂ n, closedLevel H n) =
      Submodule.span ℤ_[p] (Set.range fixed))
    (F : ℕ → J → Module.End ℤ_[p] (N → ℚ_[p]))
    (logs : ∀ᶠ n in atTop, ∃ log u : ↥(closedLevel H n) → Module.End ℤ_[p] (N → ℚ_[p]),
      (∀ i, (Submodule.map P Lat).map (u i) = Submodule.map P Lat) ∧
      (∀ i x, x ∈ Submodule.map P Lat →
        log i x = rationalTranspose H i.val (u i x) - u i x) ∧
      Submodule.span ℤ_[p] (Set.range log) = Submodule.span ℤ_[p] (Set.range (F n))) :
    ∀ᶠ n in atTop, (integralCoinvariants H n).map integralInclusion =
      Submodule.span ℤ_[p] (Set.range (Sum.elim fixed (fun j : J × N =>
        F n j.1 (P (integralInclusion (Pi.single j.2 1)))))) := by
  filter_upwards [projected_tower H P comm proj fixes full,logs] with n h hl
  obtain ⟨log,u,unit,fac,gen⟩ := hl
  rw [h,hf,differencesEqLogImage _ _ _ log u unit fac,gen,projected_basis,
    Set.Sum.elim_range,Submodule.span_union]
  have eq := actionGeneratorSpan (F n) (fun j : N => P (integralInclusion (Pi.single j 1)))
    LinearMap.id
  rw [Submodule.map_id] at eq
  exact congrArg (fun M => Submodule.span ℤ_[p] (Set.range fixed) ⊔ M) eq
end Q473Plus.Exact
