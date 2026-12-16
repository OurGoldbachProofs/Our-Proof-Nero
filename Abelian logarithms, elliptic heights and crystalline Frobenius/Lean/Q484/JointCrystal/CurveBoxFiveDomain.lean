import Q484.JointCrystal.CurveBoxAnalyticDomain
import Q484.JointCrystal.CurveBoxBalls

open Filter Q484.FourierCut Q484.Scales Q484.Tubes Q484.Crystal
open scoped Topology
namespace Q484.JointCrystal
set_option maxHeartbeats 2400000

variable {d : ℕ} {σ τ υ I J : Type} {m D : ℕ → ℕ}

def curveBoxAnalyticPole (f : (Fin d → ℝ) → ℝ) : Prop :=
  (∃ x, f x ≠ 0) ∧ ∀ x, ∃ (u : (Fin d → ℝ) → ℝ) (g : (Fin d → ℂ) → ℂ),
    ContDiffAt ℝ 1 u x ∧ 0 < u x ∧ AnalyticAt ℂ g (complexify x) ∧
    ∀ᶠ y in 𝓝 x, f y = u y * ‖g (complexify y)‖

theorem curveBoxFiveDomain (scale : PaperScale m D) {k : ℕ} (hk : 0 < k)
    (h : Fin d ≃ Col I J)
    {moving : Fin 2 → (Fin d → ℂ) → σ → ℂ}
    {fixed : Fin 2 → (Fin d → ℂ) → τ → ℂ}
    {marked : (Fin d → ℂ) → υ → ℂ}
    {f g : Fin 2 → (Fin d → ℝ) → ℝ} {p : (Fin d → ℝ) → ℝ}
    (hm : ∀ a, curveBoxPole (moving a) (f a))
    (hf : ∀ a, curveBoxPole (fixed a) (g a))
    (hp : curveBoxPole marked p)
    (am : ∀ a, curveBoxAnalyticPole (f a))
    (af : ∀ a, curveBoxAnalyticPole (g a))
    (ap : curveBoxAnalyticPole p) :
    ∀ᶠ b : ℕ in atTop, ∀ᶠ i in atTop,
      let x := smoothR (m i)
      let N := m i ^ k
      let η := 8 * (x ^ b)⁻¹
      let radius := (x^((b:ℝ)+1))⁻¹
      0 < N ∧ 0 < η ∧ radius ≤ η ∧
      ∀ [NeZero N], ∃ (bad : Finset (Fin d → ZMod N)) (Ω : Set (Fin d → ℝ)),
        bad.card * ⌊x⌋₊ ^ 40 ≤ Fintype.card (Fin d → ZMod N) ∧
        (∀ y ∉ bad, 3 * η ≤ Metric.infDist (gridPoint (torsionEquiv d N y)) Ωᶜ) ∧
        (∀ y ∈ Ω, ∀ j, η ≤ y j ∧ y j ≤ 1 - η) ∧
        generatorBalls (curveBoxGenerators h moving fixed marked) Ω η radius ((2:ℝ)^⌈x^2⌉₊) := by
  let e := Fintype.equivFin (Fin 2 ⊕ Fin 2 ⊕ Unit)
  let F := Sum.elim f (Sum.elim g (fun _ : Unit => p))
  have ha : ∀ j, curveBoxAnalyticPole (F j) := by
    rintro (a | (a | a))
    · exact am a
    · exact af a
    · exact ap
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le _) (h.symm .scalar).isLt
  filter_upwards [curveBoxAnalyticDomain scale hk hd (fun j => F (e.symm j))
    (fun j => (ha _).1) (fun j => (ha _).2)] with b hb
  filter_upwards [hb,curveBoxBalls scale b h hm hf hp] with i hi balls
  intro x N η radius
  obtain ⟨hn,he,hle,hr,hbox,hs,hbad⟩ := hi
  refine ⟨hn,he,hr,?_⟩
  intro inst
  obtain ⟨bad,hcard,hsep⟩ := hbad
  let Ω := siteDomain η (fun j => {y | F (e.symm j) y < η})
  refine ⟨bad,Ω,hcard,hsep,hbox,?_⟩
  have hx : 0 < x := smoothR_pos _
  have hη : (x ^ b)⁻¹ ≤ η := le_mul_of_one_le_left (by positivity) (by norm_num)
  have hall : ∀ y ∈ Ω, ∀ j, η ≤ F j y := by
    intro y hy j
    simpa only [Equiv.symm_apply_apply] using hs y hy (e j)
  exact (balls η Ω hη hle hbox (fun y hy a => hall y hy (.inl a))
    (fun y hy a => hall y hy (.inr (.inl a))) (fun y hy => hall y hy (.inr (.inr ())))).2

end Q484.JointCrystal

