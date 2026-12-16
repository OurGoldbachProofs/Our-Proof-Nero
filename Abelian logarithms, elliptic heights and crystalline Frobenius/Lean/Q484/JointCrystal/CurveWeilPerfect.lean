import Q484.JointCrystal.CurveWeilDet
import Q484.Height.RootBasis

namespace Q484.JointCrystal
open Q484.Height WeierstrassCurve.Affine
attribute [local instance] primeFact weierstrassAction

theorem weilBasisUnit {L A : Type} [Field L] [AddCommGroup A] (N : ℕ) (hn : N ≠ 0)
    (r : killedBy N (Additive Lˣ) ≃+ ZMod N)
    (b : killedBy N A ≃+ (ZMod N × ZMod N))
    (e : killedBy N A →+ (killedBy N A →+ killedBy N (Additive Lˣ)))
    (alt : ∀ x, e x x = 0) (perfect : ∀ x, (∀ y, e x y = 0) → x = 0) :
    IsUnit (r (e (b.symm (1,0)) (b.symm (0,1)))) := by
  letI : NeZero N := ⟨hn⟩
  let u := weilLevelTransfer N r b e (1,0) (0,1)
  have inj : Function.Injective (fun x : ZMod N => u*x) := by
    intro x y h
    have hz : u * (x-y) = 0 := by rw [mul_sub,show u*x = u*y from h,sub_self]
    have ht : b.symm (x-y,0) = 0 := by
      apply perfect
      intro z
      apply r.injective
      have he := weilLevelFormula N r b e alt (x-y,0) (b z)
      change r (e (b.symm (x-y,0)) (b.symm (b z))) = u * ((x-y)*(b z).2-0*(b z).1) at he
      rw [b.symm_apply_apply,zero_mul,sub_zero,← mul_assoc,hz,zero_mul] at he
      rw [map_zero]
      exact he
    have hv := congrArg b ht
    rw [b.apply_symm_apply,map_zero] at hv
    exact sub_eq_zero.mp (congrArg Prod.fst hv)
  obtain ⟨v,hv⟩ := (Finite.surjective_of_injective inj) 1
  exact ⟨⟨u,v,hv,(mul_comm v u).trans hv⟩,rfl⟩

variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L]
  {W W₀ : WeierstrassCurve.Affine K}

def PerfectWeil (W : WeierstrassCurve.Affine K) (L : Type) [Field L] [Algebra K L]
    [DecidableEq L] (N : ℕ) : Prop :=
  ∃ e : killedBy N (Point (W.baseChange L)) →+
      (killedBy N (Point (W.baseChange L)) →+ killedBy N (Additive Lˣ)),
    (∀ x, e x x = 0) ∧
    (∀ x, (∀ y, e x y = 0) → x = 0) ∧
    ∀ (g : L ≃ₐ[K] L) v w, rootTranslate N g (e v w) =
      e (torsionTranslate N g v) (torsionTranslate N g w)

variable [Algebra L ℂ] (d : CurveBetti W L) (d₀ : CurveBetti W₀ L)

theorem CurveBetti.weilLevelOfPerfect {N : ℕ} (hn : N ≠ 0)
    (r : killedBy N (Additive Lˣ) ≃+ ZMod N) (h : PerfectWeil W L N) :
    d.weilLevel N hn r := by
  obtain ⟨e,alt,perfect,eqv⟩ := h
  exact ⟨e,alt,weilBasisUnit N hn r (d.basis N hn) e alt perfect,eqv⟩

theorem CurveBetti.weilDetOfPerfect [CharZero L] [IsAlgClosed L]
    (h : ∀ (p : Nat.Primes) (n : ℕ), PerfectWeil W L (p.val^n) ∧ PerfectWeil W₀ L (p.val^n))
    (g : L ≃ₐ[K] L) (p : Nat.Primes) :
    (d.tate g p).val.det = (d₀.tate g p).val.det := by
  refine d.weilDet d₀ ?_ g p
  intro q n
  have hn := pow_ne_zero n q.property.ne_zero
  letI : NeZero (q.val^n) := ⟨hn⟩
  exact ⟨rootBasis _ L,d.weilLevelOfPerfect hn _ (h q n).1,
    d₀.weilLevelOfPerfect hn _ (h q n).2⟩

end Q484.JointCrystal
