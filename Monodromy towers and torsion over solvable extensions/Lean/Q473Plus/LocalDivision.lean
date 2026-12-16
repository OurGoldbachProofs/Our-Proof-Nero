import Q473Plus.PrimaryTower

noncomputable section
namespace Q473Plus
open Q473.Main Q473.Fields Q473.Variety
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  (A : AbelianVariety K) (B : AbelianVariety L)

theorem localFromDivision (p : ℕ)
    [∀ h, Finite (torsionOver A (solvableLayer K h))]
    [∀ h, Finite (torsionOver B (solvableLayer L h))]
    (eqv : ∀ n, 0 < n → Nonempty (FilteredEquiv
      (divisionLayers A p n) (divisionLayers B p n))) :
    Nonempty (FilteredEquiv (PrimaryTower A p) (PrimaryTower B p)) := by
  have : ∀ i, Finite (PrimaryTower A p i) := fun i => primaryFinite A p i
  have : ∀ i, Finite (PrimaryTower B p i) := fun i => primaryFinite B p i
  apply finiteWindows (primaryMono A p) (primaryMono B p) (primaryCover A p) (primaryCover B p)
  intro h
  obtain ⟨a,ha,ua⟩ := primaryExponent A p h
  obtain ⟨b,hb,ub⟩ := primaryExponent B p h
  let f := primaryDivision A p h (a+b) (fun x => by
    rw [pow_add, mul_smul, smul_comm, ua, smul_zero])
  let g := primaryDivision B p h (a+b) (fun x => by
    rw [pow_add, mul_smul, ub, smul_zero])
  obtain ⟨e⟩ := eqv (a+b) (by omega)
  refine ⟨(f.trans (e.restrict h)).trans g.symm, ?_⟩
  intro i _ x
  exact e.layer i (f x).val

end Q473Plus

