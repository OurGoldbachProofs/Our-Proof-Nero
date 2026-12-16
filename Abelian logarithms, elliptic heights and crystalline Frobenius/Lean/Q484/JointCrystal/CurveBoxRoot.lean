import Q484.JointCrystal.CurveFieldBounded
import Q484.JointCrystal.CurveWeilPerfect
import Q484.Readout.ShiftRoot

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Division Q484.Height Q484.Geometry Q484.Readout WeierstrassCurve.Affine
attribute [local instance] weierstrassAction
set_option maxHeartbeats 1400000

private theorem curveRootSplit (p : ℕ) (hp : p.Prime) (N : ℕ) (hn : N ≠ 0) :
    ∃ n c : ℕ, N = p ^ n * c ∧ ¬p ∣ c := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases hd : p ∣ N
    · obtain ⟨c,hc⟩ := hd
      have pos : 0 < c := Nat.pos_of_ne_zero (by intro h; simp [hc,h] at hn)
      have lt : c < N := by rw [hc]; simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt pos
      obtain ⟨n,r,he,hr⟩ := ih c lt pos.ne'
      exact ⟨n+1,r,by rw [hc,he,pow_succ',mul_assoc],hr⟩
    · exact ⟨0,N,by simp,hd⟩

variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsGalois K L]
  [IsAlgClosed L] [CharZero L] [DecidableEq L] [Algebra L ℂ]
  {W : WeierstrassCurve.Affine K} (d : CurveBetti W L)
  {B : Over (Spec (.of K))} [GrpObj B] [IsCommMonObj B]
  (b : fieldRows B L ≃+ Point (W.baseChange L))
  (hb : ∀ (g : L ≃ₐ[K] L) y, b (g • y) = g • b y)
  (pairings : ∀ (p : Nat.Primes) (n : ℕ), PerfectWeil W L (p.val^n))
  (M : IntermediateField K L) (N : ℕ) [NeZero N]
  (sub : M.fixingSubgroup ≤ divStabilizer K L N (0 : fieldRows B L))

include d hb in
private theorem curveRootFixed (g : L ≃ₐ[K] L) (hg : g ∈ divStabilizer K L N (0 : fieldRows B L))
    (m : ℕ) [NeZero m] (hm : m ∣ N) (pair : PerfectWeil W L m)
    (z : killedBy m (Additive Lˣ)) : rootTranslate m g z = z := by
  let r := rootBasis m L
  let a := d.basis m (NeZero.ne m)
  obtain ⟨e,alt,hu,he⟩ := d.weilLevelOfPerfect (NeZero.ne m) r pair
  have fixed (x : killedBy m (Point (W.baseChange L))) : torsionTranslate m g x = x := by
    apply Subtype.ext
    change g • x.val = x.val
    obtain ⟨y,hy⟩ := b.surjective x.val
    have hz : N • y = 0 := by
      apply b.injective
      rw [map_nsmul,hy,map_zero]
      obtain ⟨c,hc⟩ := hm
      rw [hc,mul_comm,mul_smul,show m • x.val = 0 from x.property,smul_zero]
    rw [← hy,← hb,(mem_divStabilizer.mp hg).1 y hz]
  obtain ⟨u,hu⟩ := hu
  have hz : e (a.symm (1,0)) (a.symm (0,↑(u⁻¹) * r z)) = z := by
    apply r.injective
    have h := weilLevelFormula m r a e alt (1,0) (0,↑(u⁻¹) * r z)
    simp only [weilLevelTransfer_apply,one_mul,zero_mul,sub_zero] at h
    change (u : ZMod m) = r (e (a.symm (1,0)) (a.symm (0,1))) at hu
    rw [h,← hu,← mul_assoc,show (u : ZMod m) * ↑(u⁻¹) = 1 from u.val_inv,one_mul]
  rw [← hz,he,fixed,fixed]

include d hb pairings sub in
theorem curveBoxMu (x : L) (hx : x ^ N = 1) : ∃ y : M, algebraMap M L y = x := by
  have mem : x ∈ M := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup M, IntermediateField.mem_fixedField_iff]
    intro g hg
    have nx : x ≠ 0 := by intro h; simp [h,zero_pow (NeZero.ne N)] at hx
    let z := Additive.ofMul (Units.mk0 x nx)
    let f := (Units.map g.toAlgHom.toRingHom.toMonoidHom).toAdditive
    have hz : N • z = 0 := by
      apply Additive.toMul.injective
      apply Units.ext
      change x ^ N = 1
      exact hx
    have fix : f z = z := by
      apply sub_eq_zero.mp
      suffices h : addOrderOf (f z - z) = 1 by
        simpa using addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq h)
      by_contra h
      obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
      obtain ⟨n,c,hc,hpc⟩ := curveRootSplit p hp N (NeZero.ne N)
      letI : NeZero (p^n) := ⟨pow_ne_zero n hp.ne_zero⟩
      have hcz : p^n • (c • z) = 0 := by rw [← mul_smul,← hc,hz]
      have hfix := curveRootFixed d b hb N g (sub hg) (p^n) (dvd_of_mul_right_eq c hc.symm)
        (pairings ⟨p,hp⟩ n) ⟨c • z,hcz⟩
      have hf : f (c • z) = c • z := congrArg Subtype.val hfix
      apply hpc
      apply hd.trans
      rw [addOrderOf_dvd_iff_nsmul_eq_zero]
      let F : Additive Lˣ →+ Additive Lˣ := f - AddMonoidHom.id (Additive Lˣ)
      change c • F z = 0
      rw [← map_nsmul]
      change f (c • z) - c • z = 0
      exact sub_eq_zero.mpr hf
    exact congrArg (fun a : Additive Lˣ => (a.toMul : L)) fix
  exact ⟨⟨x,mem⟩,rfl⟩

include d hb pairings sub in
theorem curveBoxRoot : ∃ ζ : M, ζ ^ N = 1 ∧
    ((algebraMap L ℂ).comp (algebraMap M L)) ζ =
      Complex.exp (2 * Real.pi * Complex.I / N) :=
  shiftRoot (algebraMap M L) (algebraMap L ℂ) (NeZero.pos N) (curveBoxMu d b hb pairings M N sub)

end Q484.JointCrystal



