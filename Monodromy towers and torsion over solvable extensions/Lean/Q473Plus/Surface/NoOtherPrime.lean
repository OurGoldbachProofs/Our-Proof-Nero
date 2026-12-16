import Q473Plus.Surface.BackFixed
import Q473Plus.Surface.AdelicAway

namespace Q473Plus.Surface
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473Plus.Exact.Words
open scoped commutatorElement

variable {K : Type} [Field K] {A : AbelianVariety K}
    {F : ℕ → Type*} [∀ i, Group (F i)] (ρ : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* ∀ p, F p)
    {l : ℕ} [Fact l.Prime]

def residualPlace (A : AbelianVariety K) (l : ℕ) [Fact l.Prime]
    (ρ : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* ∀ p, F p) : Prop :=
  ∃ (_ : MulAction (F l) (Space (ZMod (l^1))))
    (coord : killedBy A.Points l 1 ≃+ Space (ZMod (l^1))),
    (∀ g : Gal K, ∀ x y : killedBy A.Points l 1, g • x.val = y.val → coord y = ρ g l • coord x) ∧
    (∀ e : Space ℤ_[l] ≃ₗ[ℤ_[l]] Space ℤ_[l],
      (∀ x y, splitPair (e x) (e y) = splitPair x y) →
      ∃ g : F l, ∀ x, g • reducePair (PadicInt.toZModPow 1) x =
        reducePair (PadicInt.toZModPow 1) (e x))

theorem no_other_prime (E : IntermediateField K (AlgebraicClosure K)) [NumberField ↥E]
    (B : PullbackModel A (baseSpecMap E)) (res : residualPlace A l ρ)
    (lift : ∀ x y : F l, ∃ g : E.fixingSubgroup, ρ g.val l = ⁅x,y⁆)
    (x : SolTorsion B.variety) (hx : l • x = 0) : x = 0 := by
  obtain ⟨act,coord,eq,full⟩ := res
  letI := act
  let e := B.geometricPoints (closureIso E)
  let v : killedBy A.Points l 1 := ⟨e x.val,by
    change (l^1) • e x.val = 0
    rw [pow_one,← map_nsmul,show l • x.val = 0 from
      congrArg (fun z : SolTorsion B.variety => z.val) hx,map_zero]⟩
  obtain ⟨h,hh⟩ := back_fixed E B x
  have zero : coord v = 0 := by
    apply supportedComm_fixedZero ρ E.fixingSubgroup l lift (PadicInt.toZModPow 1)
      (ZMod.ringHom_surjective _) full h
    intro g hg
    exact (eq g.val v v (hh g hg)).symm
  have zv := coord.injective (zero.trans (map_zero coord).symm)
  apply Subtype.ext
  apply e.injective
  change e x.val = e 0
  rw [map_zero]
  exact congrArg (fun z : killedBy A.Points l 1 => z.val) zv

end Q473Plus.Surface

