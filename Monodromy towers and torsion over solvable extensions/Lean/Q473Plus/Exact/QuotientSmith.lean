import Q473Plus.Exact.QuotientIntegral

noncomputable section
namespace Q473Plus.Exact
open Module Q473.PrimeBridge Q473.DepthBridge

variable {R L I : Type*} [CommRing R] [AddCommGroup L] [Module R L]

def scalarKernel (D : Type*) [AddCommGroup D] [Module R D] (a : R) : AddSubgroup D where
  carrier := {v | a • v = 0}
  zero_mem' := smul_zero _
  add_mem' := by
    intro v w hv hw
    change a • v = 0 at hv
    change a • w = 0 at hw
    change a • (v + w) = 0
    rw [smul_add, hv, hw, add_zero]
  neg_mem' := by
    intro v hv
    change a • v = 0 at hv
    change a • (-v) = 0
    rw [smul_neg, hv, neg_zero]

def smithCharacterEquiv (D : Type*) [AddCommGroup D] [Module R D]
    (S : Submodule R L) (b : Basis I R L) (a : I → R)
    (hs : S = Submodule.span R (Set.range fun i => a i • b i)) :
    ((L ⧸ S) →ₗ[R] D) ≃+ (∀ i, scalarKernel D (a i)) where
  toFun f i := ⟨f (S.mkQ (b i)), by
    change a i • f (S.mkQ (b i)) = 0
    rw [← map_smul, ← map_smul, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero S).mpr (show a i • b i ∈ S by
        rw [hs]
        exact Submodule.subset_span ⟨i,rfl⟩), map_zero]⟩
  invFun v := S.liftQ (b.constr R (fun i => (v i).val)) (by
    rw [hs, Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_smul, Basis.constr_basis]
    exact (v i).property)
  left_inv f := by
    apply LinearMap.ext
    intro z
    obtain ⟨x,rfl⟩ := S.mkQ_surjective z
    have he : b.constr R (fun i => f (S.mkQ (b i))) = f.comp S.mkQ := by
      apply b.ext
      intro i
      rw [Basis.constr_basis, LinearMap.comp_apply]
    exact DFunLike.congr_fun he x
  right_inv v := by
    funext i
    apply Subtype.ext
    exact b.constr_basis R (fun j => (v j).val) i
  map_add' f g := by
    funext i
    exact Subtype.ext rfl

variable {p : ℕ} [Fact p.Prime] {N X : Type*} [Fintype N] [DecidableEq N]

def pointSmithEquiv [AddCommGroup X] (Γ : Type*) [Group Γ] [DistribMulAction Γ X]
    (E : LayerCoordinates p N X) (n : ℕ) (hn : 0 < n) (h : ℕ)
    (b : Basis N ℤ_[p] (N → ℤ_[p])) (e : N → ℕ)
    (hs : integralCoinvariants (LayerCoordinates.representation Γ E).range h =
      Submodule.span ℤ_[p] (Set.range fun i => (p : ℤ_[p]) ^ e i • b i)) :
    letI : Module ℤ_[p] (ZMod (p^n)) := Module.compHom _ (PadicInt.toZModPow n)
    pointFixed Γ X p n h ≃+ (∀ i, scalarKernel (ZMod (p^n)) ((p : ℤ_[p]) ^ e i)) := by
  letI : Module ℤ_[p] (ZMod (p^n)) := Module.compHom _ (PadicInt.toZModPow n)
  exact (integralPointQuotientEquiv Γ E n hn h).trans
    (smithCharacterEquiv (ZMod (p^n)) _ b (fun i => (p : ℤ_[p]) ^ e i) hs)

end Q473Plus.Exact
