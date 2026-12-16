import Q484.JointCrystal.CurveSameDet

namespace Q484.JointCrystal
open Q484.Height WeierstrassCurve.Affine
attribute [local instance] primeFact weierstrassAction
section
variable {L A : Type} [Field L] [AddCommGroup A] (N : ℕ) 
    (root : killedBy N (Additive Lˣ) ≃+ ZMod N)
    (basis : killedBy N A ≃+ (ZMod N × ZMod N))
    (e : killedBy N A →+ (killedBy N A →+ killedBy N (Additive Lˣ)))

/-- Transport both arguments and the target of the additive Weil pairing. -/
noncomputable def weilLevelTransfer :
    (ZMod N × ZMod N) →ₗ[ZMod N] (ZMod N × ZMod N) →ₗ[ZMod N] ZMod N :=
  let f : (ZMod N × ZMod N) →+ ((ZMod N × ZMod N) →ₗ[ZMod N] ZMod N) :=
    { toFun := fun v =>
        (root.toAddMonoidHom.comp ((e (basis.symm v)).comp
          basis.symm.toAddMonoidHom)).toZModLinearMap N
      map_zero' := by
        apply LinearMap.ext
        intro w
        change root (e (basis.symm 0) (basis.symm w)) = 0
        simp
      map_add' := by
        intro v u
        apply LinearMap.ext
        intro w
        change root (e (basis.symm (v + u)) (basis.symm w)) =
          root (e (basis.symm v) (basis.symm w)) + root (e (basis.symm u) (basis.symm w))
        simp }
  f.toZModLinearMap N

theorem weilLevelTransfer_apply (v w : ZMod N × ZMod N) :
    weilLevelTransfer N root basis e v w = root (e (basis.symm v) (basis.symm w)) := rfl

theorem weilLevelTransfer_alt (alt : ∀ x, e x x = 0) (v : ZMod N × ZMod N) :
    weilLevelTransfer N root basis e v v = 0 := by
  rw [weilLevelTransfer_apply, alt, map_zero]


theorem weilLevelFormula (alt : ∀ x, e x x = 0) (v w : ZMod N × ZMod N) :
    weilLevelTransfer N root basis e v w =
      weilLevelTransfer N root basis e (1,0) (0,1) * (v.1*w.2-v.2*w.1) := by
  let B := weilLevelTransfer N root basis e
  have alternating : ∀ x, B x x = 0 := weilLevelTransfer_alt N root basis e alt
  have h (x : ZMod N × ZMod N) : x = x.1 • (1,0) + x.2 • (0,1) := by
    apply Prod.ext <;> simp
  have swap : B (0,1) (1,0) = -B (1,0) (0,1) := by
    have hsum := alternating ((1,0) + (0,1))
    simp only [map_add,LinearMap.add_apply,alternating,zero_add,add_zero] at hsum
    linear_combination hsum
  change B v w = B (1,0) (0,1) * _
  conv_lhs => rw [h v,h w]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    alternating,swap,smul_eq_mul]
  ring
end

variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {W W₀ : WeierstrassCurve.Affine K} (d : CurveBetti W L) (d₀ : CurveBetti W₀ L)
  (N : ℕ) (hn : N ≠ 0) (r : killedBy N (Additive Lˣ) ≃+ ZMod N)

noncomputable def rootTranslate (g : L ≃ₐ[K] L) :=
  torsionProjection N (Units.map g.toAlgHom.toRingHom.toMonoidHom).toAdditive

def CurveBetti.weilLevel : Prop :=
  ∃ e : killedBy N (Point (W.baseChange L)) →+
      (killedBy N (Point (W.baseChange L)) →+ killedBy N (Additive Lˣ)),
    (∀ x, e x x = 0) ∧
    IsUnit (r (e ((d.basis N hn).symm (1,0)) ((d.basis N hn).symm (0,1)))) ∧
    ∀ (g : L ≃ₐ[K] L) v w, rootTranslate N g (e v w) =
      e (torsionTranslate N g v) (torsionTranslate N g w)

theorem CurveBetti.finiteDet (h : d.weilLevel N hn r) (g : L ≃ₐ[K] L) :
    (d.finiteMatrix N hn g).det = r (rootTranslate N g (r.symm 1)) := by
  obtain ⟨e,alt,hu,he⟩ := h
  let b := d.basis N hn
  let z := e (b.symm (1,0)) (b.symm (0,1))
  let f := (r.toAddMonoidHom.comp ((rootTranslate N g).comp r.symm.toAddMonoidHom)).toZModLinearMap N
  have hf : r (rootTranslate N g z) = r z * r (rootTranslate N g (r.symm 1)) := by
    have hh : f (r z) = r z * f 1 := by
      simpa only [smul_eq_mul,mul_one] using f.map_smul (r z) 1
    change r (rootTranslate N g (r.symm (r z))) = _ at hh
    rw [r.symm_apply_apply] at hh
    exact hh
  apply hu.mul_left_cancel
  change r z * _ = r z * _
  rw [← hf]
  unfold z
  rw [he]
  have H := weilLevelFormula N r b e alt (pureColumn N b g (1,0)) (pureColumn N b g (0,1))
  simp only [weilLevelTransfer_apply] at H
  have hc (x : ZMod N × ZMod N) : b.symm (pureColumn N b g x) =
      torsionTranslate N g (b.symm x) := b.symm_apply_apply _
  rw [hc,hc] at H
  simpa [finiteMatrix,pureBlock,Matrix.one_apply,Matrix.det_fin_two,b,mul_comm] using H.symm

theorem CurveBetti.weilDet
    (h : ∀ (p : Nat.Primes) (n : ℕ), ∃ r : killedBy (p.val^n) (Additive Lˣ) ≃+ ZMod (p.val^n),
      d.weilLevel _ (pow_ne_zero n p.property.ne_zero) r ∧
      d₀.weilLevel _ (pow_ne_zero n p.property.ne_zero) r)
    (g : L ≃ₐ[K] L) (p : Nat.Primes) :
    (d.tate g p).val.det = (d₀.tate g p).val.det := by
  change (d.tateMatrix g p).det = (d₀.tateMatrix g p).det
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  obtain ⟨root,h₁,h₀⟩ := h p n
  rw [RingHom.map_det,RingHom.map_det]
  change ((PadicInt.toZModPow n).mapMatrix (d.tateMatrix g p)).det =
    ((PadicInt.toZModPow n).mapMatrix (d₀.tateMatrix g p)).det
  rw [d.tateSpec,d₀.tateSpec,d.finiteDet _ _ root h₁,d₀.finiteDet _ _ root h₀]

end Q484.JointCrystal
