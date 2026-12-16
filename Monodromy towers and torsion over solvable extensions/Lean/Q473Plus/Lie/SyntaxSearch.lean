import Q473Plus.Lie.GridOps
import Q473Plus.Lie.GenericTree
import Q473Plus.Lie.TestChart

namespace Q473Plus.Lie.Grid
open Q473Plus.Effect.Atlas Q473Plus.Lie.Greenberg Greenberg.RawOps MvPolynomial
attribute [local instance] MvPolynomial.algebraMvPolynomial

variable {σ : Type} [Fintype σ] [DecidableEq σ] [Encodable σ]
    {n m : ℕ} (a : Fin m → Option (Fin n) → Option (Fin n) → Formula ℤ σ)
    (f : Formula ℤ σ) (F : List (Formula ℤ σ))

def checker := (ops σ).verify
  ((ops (Option σ)).testChart (.var none) Formula.lift a) f F

def Solvable : Prop :=
  GenericSolution (fun t i j => poly id (a t i j)) (poly id f) (inputs (poly id) F)

theorem terminates (h : Solvable a f F) : ∃ u, checker a f F u = true := by
  classical
  have hu : ∀ a ∈ (Submonoid.pos ℤ).map (C (σ := σ)), ∃ n : ℕ, 0 < n ∧ a = n := by
    rintro _ ⟨z,hz,rfl⟩
    change 0 < z at hz
    refine ⟨z.toNat,by omega,?_⟩
    rw [← map_natCast (C (σ := σ) : ℤ →+* MvPolynomial σ ℤ),Int.toNat_of_nonneg hz.le]
  obtain ⟨v,hv⟩ := generic_tree (B := MvPolynomial σ ℚ) _ hu _ _ _ h
  obtain ⟨u,hu⟩ := lift_verified ops_models
    (packet_lift ops_models.onto option_models.onto (fun t i j => poly id (a t i j)))
    _ _ _ hv
  refine ⟨u,?_⟩
  apply (verify_spec ops_models
    (testChart_spec option_models univPoly_X univPoly_lift a) f F u).mpr
  rw [hu]
  exact hv

def tree (h : Solvable a f F) :=
  (ops σ).search ((ops (Option σ)).testChart (.var none) Formula.lift a)
    f F (terminates a f F h)

def constant (h : Solvable a f F) : ℕ := ApproxTree.threshold (tree a f F h).val

theorem constant_spec (h : Solvable a f F) :
    ∃ u, ApproxTree.check (chartTest (fun t i j => poly id (a t i j)))
      (poly id f) (inputs (poly id) F) u = true ∧
      ApproxTree.threshold u = constant a f F h := by
  let v := tree a f F h
  exact ⟨_,(verify_spec ops_models
    (testChart_spec option_models univPoly_X univPoly_lift a) f F v.val).mp v.property,
    cost_eq _ _ v.val⟩

end Q473Plus.Lie.Grid
