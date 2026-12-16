import Q484.JointCrystal.CurveBoxBallsChart

namespace Q484.JointCrystal
open Q484.Crystal Q484.FourierCut Q484.Scales Filter
noncomputable section
set_option maxHeartbeats 2500000

variable {d : ℕ} {σ τ υ I J : Type} {m D : ℕ → ℕ}

def curveBoxAuxExp (h : Fin d ≃ Col I J) (t : ℂ) (y : Fin d → ℂ) (j : J × Bool) : ℂ :=
  Complex.exp ((if j.2 then t else -t) * y (h.symm (.center j.1)))

theorem curveBoxAuxExp_pole [Fintype J] (h : Fin d ≃ Col I J) (t : ℂ) :
    curveBoxPole (curveBoxAuxExp h t) (fun _ => 1) := by
  have ht : curveBoxPole (curveBoxAuxExp h t) (fun _ => ‖(1 : ℂ)‖) := by
    refine curveBoxPole.quotient (d := d) (show (0:ℝ) < 1 by norm_num) 0
      (curveBoxAuxExp h t) (curveBoxAuxExp h t) (fun _ => 1) ?_ ?_ ?_
    · intro y _
      exact analyticAt_const
    · intro j y _
      let p : (Fin d → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (h.symm (.center j.1))
      have ha : AnalyticAt ℂ (fun _ : Fin d → ℂ => if j.2 then t else -t) y := analyticAt_const
      exact (ha.mul (p.analyticAt y)).cexp
    · intros
      simp
  simpa only [norm_one] using ht

def curveBoxAux (h : Fin d ≃ Col I J) (t : ℂ)
    (torsion : I → (Fin d → ℂ) → υ → ℂ) (y : Fin d → ℂ) :
    (I × υ) ⊕ (J × Bool) → ℂ :=
  Sum.elim (fun j => torsion j.1 y j.2) (curveBoxAuxExp h t y)

theorem curveBoxAuxBalls [Fintype I] [Fintype J]
    (scale : PaperScale m D) (b : ℕ) (h : Fin d ≃ Col I J) (t : ℂ)
    {moving : Fin 2 → (Fin d → ℂ) → σ → ℂ}
    {fixed : Fin 2 → (Fin d → ℂ) → τ → ℂ}
    {torsion : I → (Fin d → ℂ) → υ → ℂ}
    {f g : Fin 2 → (Fin d → ℝ) → ℝ} {p : I → (Fin d → ℝ) → ℝ}
    (hm : ∀ a, curveBoxPole (moving a) (f a))
    (hf : ∀ a, curveBoxPole (fixed a) (g a))
    (ht : ∀ a, curveBoxPole (torsion a) (p a)) :
    ∀ᶠ i in atTop,
    let x := smoothR (m i)
    ∀ (η : ℝ) (Ω : Set (Fin d → ℝ)), (x ^ b)⁻¹ ≤ η → η ≤ 1 →
      (∀ y ∈ Ω, ∀ j, η ≤ y j ∧ y j ≤ 1 - η) →
      (∀ y ∈ Ω, ∀ a, η ≤ f a y) → (∀ y ∈ Ω, ∀ a, η ≤ g a y) →
      (∀ y ∈ Ω, ∀ a, η ≤ p a y) →
      (x^((b:ℝ)+1))⁻¹ ≤ η ∧
      generatorBalls (curveBoxGenerators h moving fixed (curveBoxAux h t torsion)) Ω η
        (x^((b:ℝ)+1))⁻¹ ((2:ℝ)^⌈x^2⌉₊) := by
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le _) (h.symm .scalar).isLt
  filter_upwards [curveBoxBalls scale b h hm hf (curveBoxAuxExp_pole h t),
    eventually_all.mpr (fun a => (ht a).scale scale b hd)] with i hb hu
  intro x η Ω hη hle hbox hfm hfg hfp
  obtain ⟨hr,hb⟩ := hb η Ω hη hle hbox hfm hfg (fun _ _ => hle)
  refine ⟨hr,?_⟩
  intro y hy
  have ha (a) := hu a η Ω hη hle hbox (fun u h' => hfp u h' a) y hy
  obtain ⟨hc,hn⟩ := hb y hy
  constructor
  · rintro (j | (j | (j | (j | j))))
    · exact hc (.inl j)
    · exact hc (.inr (.inl j))
    · exact hc (.inr (.inr (.inl j)))
    · exact (ha j.1).1 j.2
    · exact hc (.inr (.inr (.inr j)))
  · intro u h'
    rintro (j | (j | (j | (j | j))))
    · exact hn u h' (.inl j)
    · exact hn u h' (.inr (.inl j))
    · exact hn u h' (.inr (.inr (.inl j)))
    · exact (ha j.1).2 u h' j.2
    · exact hn u h' (.inr (.inr (.inr j)))

end
end Q484.JointCrystal

