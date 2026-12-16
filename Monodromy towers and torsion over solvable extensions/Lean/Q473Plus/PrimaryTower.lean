import Q473Plus.Conjugate
import Q473Plus.Windows
import Q473Plus.Rigidity

noncomputable section
namespace Q473Plus
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge
variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)

abbrev PrimaryTower (p : ℕ) := primaryLayers id (layers A) p

theorem primaryMono (p : ℕ) : Monotone (PrimaryTower A p) :=
  fun _ _ h _ hx => layers_mono A h hx

theorem primaryCover (p : ℕ) (x : primaryPart (SolTorsion A) p) :
    ∃ h, x ∈ PrimaryTower A p h := exhausts A x.val

theorem primaryFinite (p h : ℕ) [Finite (torsionOver A (solvableLayer K h))] :
    Finite (PrimaryTower A p h) :=
  Finite.of_injective (fun x => (⟨x.val.val.val,x.property⟩ :
    torsionOver A (solvableLayer K h))) (by
      intro x y he
      exact Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun z : torsionOver A (solvableLayer K h) => z.val) he))))

theorem primaryExponent (p h : ℕ) [Finite (PrimaryTower A p h)] :
    ∃ n : ℕ, 0 < n ∧ ∀ x : PrimaryTower A p h, (p^n) • x.val.val.val = 0 := by
  classical
  letI := Fintype.ofFinite (PrimaryTower A p h)
  have ex : ∀ x : PrimaryTower A p h, ∃ k : ℕ, (p^k) • x.val.val.val = 0 := by
    intro x
    obtain ⟨k,hk⟩ := x.val.property
    exact ⟨k,congrArg (fun z : SolTorsion A => z.val) hk⟩
  choose k hk using ex
  refine ⟨Finset.univ.sup k + 1, Nat.succ_pos _, fun x => ?_⟩
  have le : k x ≤ Finset.univ.sup k + 1 :=
    (Finset.le_sup (f := k) (Finset.mem_univ x)).trans (Nat.le_succ _)
  obtain ⟨m,hm⟩ := pow_dvd_pow p le
  rw [hm, mul_smul, smul_comm, hk, smul_zero]

def primaryDivision (p h n : ℕ)
    (bound : ∀ x : PrimaryTower A p h, (p^n) • x.val.val.val = 0) :
    PrimaryTower A p h ≃+ divisionLayers A p n h where
  toFun x := ⟨⟨x.val.val.val,bound x⟩,x.property⟩
  invFun y := ⟨⟨⟨y.val.val,fun σ hσ => y.property.1 σ
    (IntermediateField.fixingSubgroup_le (solvableLayer_le_solvableClosure K h) hσ),
    y.property.2⟩, n, Subtype.ext y.val.property⟩, y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

end Q473Plus

