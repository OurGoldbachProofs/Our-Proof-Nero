import Q484.Signed.SigmaGermPoint
import Q484.Signed.SigmaGermOps
import Q484.Signed.SigmaGermOrigin
import Q484.Crystal.Chord

namespace Q484.Signed
open PowerSeries Filter Topology Q484.Crystal WeierstrassCurve.Affine

variable {K : Type*} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
    [CompleteSpace K] [DecidableEq K]

private theorem cm_sub_germ {x y : LaurentSeries K} {z a b : K}
    (hx : SigmaGermValue x z a) (hy : SigmaGermValue y z b) :
    SigmaGermValue (x-y) z (a-b) := by
  simpa only [map_neg,map_one,neg_one_mul,sub_eq_add_neg] using
    hx.add ((SigmaGermValue.const z (-1)).mul hy)

private theorem cm_eval_chord (E : WeierstrassCurve K)
    {x y u v r s : LaurentSeries K} {z X Y U V R S : K} (hz : z ≠ 0)
    (hx : SigmaGermValue x z X) (hy : SigmaGermValue y z Y)
    (hu : SigmaGermValue u z U) (hv : SigmaGermValue v z V)
    (hr : SigmaGermValue r z R) (hs : SigmaGermValue s z S)
    (ch : chordEquations (E.map (algebraMap K (LaurentSeries K))) x y u v r s) :
    chordEquations E X Y U V R S := by
  have dx := cm_sub_germ hx hu
  have dy := cm_sub_germ hy hv
  have e := (((hr.add (SigmaGermValue.const z E.a₂)).add hx).add hu).mul (dx.mul dx)
  have f := (dy.mul dy).add (((SigmaGermValue.const z E.a₁).mul dy).mul dx)
  have g := (((hs.add hy).add ((SigmaGermValue.const z E.a₁).mul hr)).add
    (SigmaGermValue.const z E.a₃)).mul dx
  have k := dy.mul (cm_sub_germ hx hr)
  simp only [chordEquations,WeierstrassCurve.map,pow_two] at ch ⊢
  rw [ch.1] at e
  rw [ch.2] at g
  exact ⟨e.unique f hz,g.unique k hz⟩

private theorem cm_chart_chord {E : WeierstrassCurve K} {v : PowerSeries K}
    (d : SigmaFormalChart E v) {a b c : K} {P Q R : E.toAffine.Point}
    (hp : d.atPoint a P) (hq : d.atPoint b Q) (hr : d.atPoint c R)
    (ne : P ≠ Q)
    (ch : chordEquations E (affineCoords E.toAffine P false) (affineCoords E.toAffine P true)
        (affineCoords E.toAffine Q false) (affineCoords E.toAffine Q true)
        (affineCoords E.toAffine R false) (affineCoords E.toAffine R true)) :
    P + Q = R := by
  obtain ⟨a₁,b₁,_,_,_,h₁,rfl⟩ := hp
  obtain ⟨a₂,b₂,_,_,_,h₂,rfl⟩ := hq
  obtain ⟨a₃,b₃,_,_,_,h₃,rfl⟩ := hr
  have e : chordEquations E (a₁/b₁) (-1/b₁) (a₂/b₂) (-1/b₂) (a₃/b₃) (-1/b₃) := ch
  refine (chord_add_iff h₁ h₂ h₃ ?_).mpr e
  intro eq
  have t := e.1
  rw [eq,sub_self,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero,mul_zero,add_zero] at t
  have ey := sub_eq_zero.mp (eq_zero_of_pow_eq_zero t.symm)
  apply ne
  rw [Point.some.injEq]
  exact ⟨eq,ey⟩

set_option maxHeartbeats 2000000 in
theorem cm_sum_germ (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (E : WeierstrassCurve K) [E.IsElliptic] (h1 : E.a₁ = 0) (h3 : E.a₃ = 0)
    {v : PowerSeries K} (d : SigmaFormalChart E v)
    (x y : LaurentSeries K) (ox : x.order = -2) (oy : y.order = -3)
    (hx : algebraMap (PowerSeries K) (LaurentSeries K) (X^2) * x =
      algebraMap (PowerSeries K) (LaurentSeries K) (1 + X^2 * v))
    (ht : -x/y = algebraMap (PowerSeries K) (LaurentSeries K) d.t)
    (a b c : Kˣ) (hne : a ≠ b)
    (ch : chordEquations (E.map (algebraMap K (LaurentSeries K)))
      (sigmaLaurentScale a x) (sigmaLaurentScale a y)
      (sigmaLaurentScale b x) (sigmaLaurentScale b y)
      (sigmaLaurentScale c x) (sigmaLaurentScale c y)) :
    ∀ᶠ z in 𝓝 (0 : K), z ≠ 0 → ∀ A B, d.atPoint (z*(a : K)) A →
      d.atPoint (z*(b : K)) B → d.atPoint (z*(c : K)) (A+B) := by
  have point := d.germPoint_eventually p h1 h3
  obtain ⟨s,hs,inj⟩ := d.local_injective p d.germPoint d.germPoint_zero point
  have germ := sigma_germ_origin p E d x y ox oy hx ht
  have near (l : Kˣ) : ∀ᶠ z : K in 𝓝 0, z ≠ 0 →
      (l : K)*z ∈ s ∧ d.atPoint ((l : K)*z) (d.germPoint ((l : K)*z)) ∧
      SigmaGermValue (sigmaLaurentScale l x) z (affineCoords E.toAffine (d.germPoint ((l : K)*z)) false) ∧
      SigmaGermValue (sigmaLaurentScale l y) z (affineCoords E.toAffine (d.germPoint ((l : K)*z)) true) := by
    have tend : Tendsto (fun z : K => (l : K)*z) (𝓝 0) (𝓝 0) := by
      simpa only [mul_zero] using (show Continuous (fun z : K => (l : K)*z) from
        continuous_const.mul continuous_id).tendsto 0
    filter_upwards [tend hs,tend.eventually point,tend.eventually germ] with z h pz gz
    intro hz
    have nz := mul_ne_zero l.ne_zero hz
    obtain ⟨xx,yy⟩ := gz nz _ (pz nz)
    exact ⟨h,pz nz,xx.scale l,yy.scale l⟩
  filter_upwards [near a,near b,near c] with z ha hb hc
  intro hz A B hA hB
  rw [mul_comm z] at hA hB ⊢
  obtain ⟨sa,pa,xa,ya⟩ := ha hz
  obtain ⟨sb,pb,xb,yb⟩ := hb hz
  obtain ⟨_,pc,xc,yc⟩ := hc hz
  have ne : d.germPoint ((a : K)*z) ≠ d.germPoint ((b : K)*z) :=
    fun e => hne (Units.ext (mul_right_cancel₀ hz (inj sa sb e)))
  have eq := cm_chart_chord d pa pb pc ne (cm_eval_chord E hz xa ya xb yb xc yc ch)
  rw [SigmaFormalChart.atPoint_unique hA pa,SigmaFormalChart.atPoint_unique hB pb,eq]
  exact pc

end Q484.Signed

