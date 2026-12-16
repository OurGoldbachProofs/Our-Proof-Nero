import Q473Plus.Surface.BracketNakayama
import Q473Plus.Surface.BracketDerived

namespace Q473Plus.Surface
open Matrix Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge
open Q473Plus.Exact Q473Plus.Lie

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

theorem surface_exp_error (D c a b v w : ℤ_[p]) (L j : ℕ) (hj : 4*L+3 ≤ j)
    {M : Matrix (Fin 4) (Fin 4) ℤ_[p]}
    (hM : M ∈ scaledF D ((p : ℤ_[p])^L) c a b (p : ℤ_[p]) j)
    {X : Fin 4 → ℤ_[p]} (hX : X ∈ surfaceP D ((p : ℤ_[p])^L) v w)
    (Z : Fin 4 → ℤ_[p]) (f : ℕ → Fin 4 → ℤ_[p]) (sum : HasSum f Z)
    (term : ∀ n : ℕ, (Nat.factorial (n+2) : ℤ_[p]) • f n = M^(n+2) *ᵥ X) :
    Z ∈ Ideal.span {(p : ℤ_[p])} •
      (surfaceProduct D ((p : ℤ_[p])^L) c a b v w).map ((p : ℤ_[p])^j • LinearMap.id) := by
  let P := surfaceP D ((p : ℤ_[p])^L) v w
  let T := (surfaceProduct D ((p : ℤ_[p])^L) c a b v w).map ((p : ℤ_[p])^j • LinearMap.id)
  have act (Y : Fin 4 → ℤ_[p]) (hY : Y ∈ P) : M *ᵥ Y ∈ T := by
    obtain ⟨N,hN,rfl⟩ := hM
    refine ⟨N *ᵥ Y,Submodule.subset_span ⟨N,hN,Y,hY,rfl⟩,?_⟩
    simp [smul_mulVec]
  have powers (n : ℕ) : M^n *ᵥ X ∈ scaled (p : ℤ_[p]) (3*n) P := by
    induction n with
    | zero =>
      refine ⟨X,hX,?_⟩
      change (p : ℤ_[p])^(3*0) • X = M^0 *ᵥ X
      simp
    | succ n ih =>
      obtain ⟨Y,hY,eq⟩ := ih
      change (p : ℤ_[p])^(3*n) • Y = M^n *ᵥ X at eq
      obtain ⟨W,hW,hEq⟩ := scaled_surface_small D c a b (p : ℤ_[p]) v w L j 3 hj hM Y
      change (p : ℤ_[p])^3 • W = M *ᵥ Y at hEq
      refine ⟨W,hW,?_⟩
      change (p : ℤ_[p])^(3*(n+1)) • W = M^(n+1) *ᵥ X
      rw [pow_succ' M,← mulVec_mulVec,← eq,mulVec_smul,← hEq,smul_smul,← pow_add,
        Nat.mul_succ]
  have mem (n : ℕ) : f n ∈ scaled (p : ℤ_[p]) 1 T := by
    obtain ⟨u,hu⟩ := padicFactor (p := p) (Nat.factorial (n+2)) (Nat.factorial_pos _)
    apply cancel_denominator (p : ℤ_[p]) _ u hu (smul_right_injective _ (pow_ne_zero _ (NeZero.ne _)))
    rw [term]
    have cost := multiplicity_factorial_le p (n+2)
    apply scaled_anti (p : ℤ_[p]) T
      (show multiplicity p (Nat.factorial (n+2)) + 1 ≤ 3*(n+1) by omega)
    obtain ⟨Y,hY,eq⟩ := powers (n+1)
    change (p : ℤ_[p])^(3*(n+1)) • Y = M^(n+1) *ᵥ X at eq
    refine ⟨_,act Y hY,?_⟩
    change (p : ℤ_[p])^(3*(n+1)) • (M *ᵥ Y) = M^(n+2) *ᵥ X
    rw [← mulVec_smul,eq,mulVec_mulVec,← pow_succ']
  have fg : (scaled (p : ℤ_[p]) 1 T).FG := IsNoetherian.noetherian _
  have hz : Z ∈ scaled (p : ℤ_[p]) 1 T := by
    apply (Submodule.isCompact_of_fg fg).isClosed.mem_of_tendsto sum
    exact Filter.Eventually.of_forall fun s =>
      (scaled (p : ℤ_[p]) 1 T).sum_mem (fun i _ => mem i)
  obtain ⟨Y,hY,eq⟩ := hz
  change (p : ℤ_[p])^1 • Y = Z at eq
  rw [pow_one] at eq
  rw [← eq]
  exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton _)) hY

theorem surface_index_exp (A : AbelianVariety K)
    (B : LayerCoordinates p (Fin 4) A.Points) (h : ℕ)
    (D c a b v w : ℤ_[p]) (L j : ℕ) (hj : 4*L+3 ≤ j)
    (E : (Fin 4 → ℤ_[p]) ≃ₗ[ℤ_[p]] surfaceP D ((p : ℤ_[p])^L) v w)
    (log : Subgroup.derivedSeries (LayerCoordinates.representation (Gal K) B).range h →
      Matrix (Fin 4) (Fin 4) ℤ_[p])
    (span : Submodule.span ℤ_[p] (Set.range log) =
      scaledF D ((p : ℤ_[p])^L) c a b (p : ℤ_[p]) j)
    (expansion : ∀ i X, ∃ f : ℕ → Fin 4 → ℤ_[p],
      HasSum f ((E (integralTranspose (LayerCoordinates.representation (Gal K) B).range h i X
        - X)).val - log i *ᵥ (E X).val) ∧
      ∀ n : ℕ, (Nat.factorial (n+2) : ℤ_[p]) • f n = (log i)^(n+2) *ᵥ (E X).val) :
    (integralCoinvariants (LayerCoordinates.representation (Gal K) B).range h).toAddSubgroup.index =
      ((surfaceProduct D ((p : ℤ_[p])^L) c a b v w).toAddSubgroup.map
        (fourScale p j)).relIndex (surfaceP D ((p : ℤ_[p])^L) v w).toAddSubgroup := by
  apply surface_index_near A B h D c a b v w L j (by omega) E log span
  intro i X
  obtain ⟨f,sum,term⟩ := expansion i X
  have hm : log i ∈ scaledF D ((p : ℤ_[p])^L) c a b (p : ℤ_[p]) j := by
    rw [← span]
    exact Submodule.subset_span ⟨i,rfl⟩
  exact surface_exp_error D c a b v w L j hj hm (E X).property _ f sum term

end Q473Plus.Surface

