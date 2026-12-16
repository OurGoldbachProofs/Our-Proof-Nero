import Q484.Height.MarkedRepresentation
import Q484.Readout.Restrict

namespace Q484.Height
variable {E A Γ Δ : Type*} [AddCommGroup E] [AddCommGroup A]
  (N : ℕ) (j : E →+ A) (P : E)

def markedBaseChange : MarkedDivision N P → MarkedDivision N (j P) :=
  Quotient.map (divisionRepMap N j P) (divisionRepMap_rel N j P)

theorem markedBaseChange_injective (hj : Function.Injective j) :
    Function.Injective (markedBaseChange N j P) := by
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  intro x y h
  have hr : (divisionSetoid N (j P)).r (divisionRepMap N j P x) (divisionRepMap N j P y) :=
    Quotient.exact h
  obtain ⟨t,ht,hy⟩ := hr
  apply Quotient.sound
  refine ⟨t,ht,hj ?_⟩
  change j y.2.val = j x.2.val + t • j P at hy
  rw [map_add,map_zsmul,hy]

variable [Group Γ] [Group Δ] [DistribMulAction Γ E] [DistribMulAction Δ A]

theorem markedBaseChange_action (g : Γ) (d : Δ)
    (fixed : ∀ a : Γ, a • P = P) (fixed' : ∀ a : Δ, a • j P = j P)
    (comm : ∀ y, j (g • y) = d • j y) (z : MarkedDivision N P) :
    markedBaseChange N j P (markedTranslate N P fixed g z) =
      markedTranslate N (j P) fixed' d (markedBaseChange N j P z) := by
  refine Quotient.inductionOn z ?_
  intro x
  apply Quotient.sound
  refine ⟨0,?_,?_⟩
  · change x.1 = x.1 + (0 : ℤ) * N
    simp
  · change d • j x.2.val = j (g • x.2.val) + (0 : ℤ) • j P
    rw [comm,zero_smul,add_zero]

variable {K L Ω I : Type*} [Field K] [Field L] [Field Ω]
  [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] [Normal K L]
  [DistribMulAction (L ≃ₐ[K] L) E] [DistribMulAction (Ω ≃ₐ[K] Ω) A]

theorem markedBaseChange_restrict
    (fixed : ∀ a : L ≃ₐ[K] L, a • P = P) (fixed' : ∀ a : Ω ≃ₐ[K] Ω, a • j P = j P)
    (coord : E → I → L) (geom : A → I → Ω)
    (separates : Function.Injective geom)
    (base : ∀ a i, geom (j a) i = algebraMap L Ω (coord a i))
    (localAct : ∀ (τ : L ≃ₐ[K] L) a i, coord (τ • a) i = τ (coord a i))
    (globalAct : ∀ (σ : Ω ≃ₐ[K] Ω) b i, geom (σ • b) i = σ (geom b i))
    (σ : Ω ≃ₐ[K] Ω) (z : MarkedDivision N P) :
    markedBaseChange N j P (markedTranslate N P fixed (σ.restrictNormal L) z) =
      markedTranslate N (j P) fixed' σ (markedBaseChange N j P z) :=
  markedBaseChange_action N j P _ _ fixed fixed'
    (Q484.Readout.restrictPointAction j coord geom separates base localAct globalAct σ) z

end Q484.Height
