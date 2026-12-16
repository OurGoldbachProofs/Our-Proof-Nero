import Q484.Signed.KummerRationalPlaces

namespace Q484.Signed
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ

/-- For each chosen embedding, normality of the algebraic closure of ℚ
gives the compatible restriction of local automorphisms. -/
def rationalLocalDataOfEmbeddings
    (emb : ∀ v : RationalPlace, Ω →ₐ[ℚ] rationalLocalClosure v) : RationalLocalData := by
  letI : ∀ v : RationalPlace, Algebra Ω (rationalLocalClosure v) :=
    fun v => (emb v).toRingHom.toAlgebra
  letI : ∀ v : RationalPlace, IsScalarTower ℚ Ω (rationalLocalClosure v) :=
    fun v => IsScalarTower.of_algebraMap_eq fun x => ((emb v).commutes x).symm
  refine ⟨emb, fun v => (AlgEquiv.restrictNormalHom Ω).comp (rationalLocalAction v), ?_⟩
  intro v g x
  exact (rationalLocalAction v g).restrictNormal_commutes Ω x

def rationalLocalData : RationalLocalData :=
  rationalLocalDataOfEmbeddings (fun _ => IsAlgClosed.lift)

theorem rationalLocalData_nonempty : Nonempty RationalLocalData := ⟨rationalLocalData⟩

end
end Q484.Signed
