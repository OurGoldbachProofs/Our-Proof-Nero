import Q484.JointCrystal.CurveBoxShiftFactor

namespace Q484.JointCrystal.CurveBoxShiftData
open Q484.Crystal Q484.Signed Q484.HeightGrid PowerSeries Filter Topology
set_option maxHeartbeats 3800000

theorem regularLift {K V A L J E : Type} [AddCommGroup E] [NontriviallyNormedField K] [CharZero K]
    [CompleteSpace K] [IsUltrametricDist K] [DecidableEq K] [AddCommGroup V]
    [AddCommGroup A] [AddCommGroup L] {D : CurveBoxShort K V}
    (C₀ : CurveBoxShiftData D A L) (active : J → Prop) [DecidablePred active]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {W : WeierstrassCurve.Affine K} [W.IsElliptic] {v : PowerSeries K}
    (d : SigmaFormalChart W v) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (ht : hParameter D.X₀ D.Y₀ = d.t) (hX : D.X₀*d.w = X^2*d.t) (hY : D.Y₀*d.w = X^3)
    (T : A →+ W.Point) (l : L →+ W.Point) (hi : Function.Injective T)
    (tors : ∀ a, ∃ n : ℕ, 0 < n ∧ n • a = (0 : A))
    (hl : ∀ z (n : ℕ), 0 < n → n • l z = 0 → l z = 0)
    (hx : ∀ a z, C₀.x a z = affineCoords W (T a + l z) false)
    (hy : ∀ a z, C₀.y a z = 2*affineCoords W (T a + l z) true)
    (hm : ∀ a b z w, C₀.m a b z w = curveBoxSlope W (T a + l z) (T b + l w))
    {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hfac : ∀ n : ℕ, r^n ≤ ‖(n.factorial : K)‖) :
    ∃ S ∈ 𝓝[≠] (0 : K), ∀ (t : J → K), (∀ j, t j ∈ S) →
      ∀ (q : J → L), (∀ j, l (q j) = d.germPoint (t j)) →
      (Fin 7 ↪ A) → ∀ a₀ b₀ : A, a₀ ≠ 0 → b₀ ≠ 0 → a₀ ≠ b₀ → a₀ ≠ -b₀ →
      ∀ (i : (J → Additive Kˣ) →+ E) (π : E →+ W.Point),
      (∀ y, π y = 0 ↔ ∃ z, i z = y) → Function.Surjective π →
      ∀ (c : E → J → K) (f : J → W.Point → W.Point → K),
      (∀ a, a ≠ 0 → ∀ z y, π y = T a + l z → ∀ j, c y j ≠ 0) →
      (∀ a, a ≠ 0 → ∀ z y, π y = T a + l z → ∀ u j,
        c (y + i u) j = c y j * ((u j).toMul : K)) →
      (∀ j, active j → ∀ b, b ≠ 0 → ∀ w, CurveBoxRegularFrame (T b + l w)
        (d.germPoint (t j)) (hValue d.t (t j)) d.germPoint (f j (T b+l w))) →
      (∀ a b, a ≠ 0 → b ≠ 0 → a ≠ b → a ≠ -b →
        ∀ z w u v, π u = T a + l z → π v = T b + l w →
        ∀ j, c (u+v) j = c u j * c v j *
          (if active j then f j (T b+l w) (T a+l z) else 1)) →
      ∃ (s : A →+ E) (e : L →+ E), (∀ a, π (s a) = T a) ∧ (∀ z, π (e z) = l z) ∧
        ∀ a, a ≠ 0 → ∀ z j, c (s a + e z) j = C₀.value active t a z j := by
  let S := {u : K | u ≠ 0 ∧ D.B*‖u‖ < 1 ∧ (D.B/r/r)*‖u‖ < 1 ∧
    d.germPoint u ≠ 0 ∧ affineCoords W (d.germPoint u) false = hValue d.t u / hValue d.w u ∧
    affineCoords W (d.germPoint u) true = -1 / hValue d.w u}
  have small (B : ℝ) : ∀ᶠ u : K in 𝓝[≠] 0, B*‖u‖ < 1 :=
    ((continuousAt_const.mul continuousAt_id.norm).eventually
      (gt_mem_nhds (by simp)) : ∀ᶠ u : K in 𝓝 0, B*‖u‖ < 1).filter_mono nhdsWithin_le_nhds
  have ball : S ∈ 𝓝[≠] (0 : K) := by
    filter_upwards [curveBoxMarkedGerm p d h₁ h₃,small D.B,small (D.B/r/r),
      show ∀ᶠ u : K in 𝓝[≠] 0, u ≠ 0 from self_mem_nhdsWithin] with u h a b n
    exact ⟨n,a,b,h⟩
  refine ⟨S,ball,?_⟩
  intro t ts q hq size a₀ b₀ ha₀ hb₀ ne₀ op₀ i π hex hp c f hn he frame law
  apply C₀.lift active t hr hr₁ hfac (fun j => (ts j).2.2.1) size a₀ b₀ ha₀ hb₀ ne₀ op₀
    i π hex hp T l c hn he
  intro a b ha hb ne op z w u v hu hv j
  obtain ⟨n,sm,_,hQ,hqx,hqy⟩ := ts j
  have mult := C₀.factorLaw active p d h₁ h₂ h₃ ht hX hY T l hi tors hl hx hy hm
    t j (q j) (hq j) sm n hQ hqx hqy a b ha hb ne op z w _ (fun h => frame j h b hb w)
  rw [law a b ha hb ne op z w u v hu hv j,mul_assoc,mult,mul_one]

end Q484.JointCrystal.CurveBoxShiftData
