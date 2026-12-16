import Q484.JointCrystal.CurveBoxShiftData
import Q484.JointCrystal.CurveBoxShiftExtend

namespace Q484.JointCrystal.CurveBoxShiftData
open Q484.Height
set_option maxHeartbeats 3600000

theorem lift {K A L V E J G : Type} [NormedField K] [CharZero K]
    [CompleteSpace K] [IsUltrametricDist K] [AddCommGroup A] [AddCommGroup L]
    [AddCommGroup V] [AddCommGroup E] [AddCommGroup G] {D : CurveBoxShort K V}
    (C₀ : CurveBoxShiftData D A L) (active : J → Prop) [DecidablePred active] (t : J → K)
    {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hfac : ∀ n : ℕ, r^n ≤ ‖(n.factorial : K)‖)
    (ht : ∀ j, (D.B/r/r)*‖t j‖ < 1)
    (size : Fin 7 ↪ A) (a₀ b₀ : A) (ha₀ : a₀ ≠ 0) (hb₀ : b₀ ≠ 0)
    (ne₀ : a₀ ≠ b₀) (op₀ : a₀ ≠ -b₀)
    (i : (J → Additive Kˣ) →+ E) (p : E →+ G)
    (hex : ∀ y, p y = 0 ↔ ∃ z, i z = y) (hp : Function.Surjective p)
    (T : A →+ G) (l : L →+ G) (c : E → J → K)
    (hn : ∀ a, a ≠ 0 → ∀ z y, p y = T a + l z → ∀ j, c y j ≠ 0)
    (he : ∀ a, a ≠ 0 → ∀ z y, p y = T a + l z → ∀ u j,
      c (y + i u) j = c y j * ((u j).toMul : K))
    (law : ∀ a b, a ≠ 0 → b ≠ 0 → a ≠ b → a ≠ -b →
      ∀ z w u v, p u = T a + l z → p v = T b + l w →
      ∀ j, c (u+v) j * C₀.factor active t a b z w j = c u j * c v j) :
    ∃ (s : A →+ E) (e : L →+ E), (∀ a, p (s a) = T a) ∧ (∀ z, p (e z) = l z) ∧
      ∀ a, a ≠ 0 → ∀ z j, c (s a + e z) j = C₀.value active t a z j := by
  have nz := C₀.nonzero active t hr hr₁ hfac ht
  have prod := C₀.product active t hr hr₁ hfac ht
  have sec := curveBoxShiftCocycle size p T c (fun j a => C₀.value active t a 0 j)
    (fun j a ha => nz a ha 0 j)
  have chart : ∀ a, a ≠ 0 → ∀ q : J → K, (∀ j, q j ≠ 0) →
      ∃! y, p y = T a ∧ ∀ j, c y j = q j := by
    intro a ha q hq
    exact curveBoxFibre i p hex _ (hp (T a)) c
      (fun y h => hn a ha 0 y (by simpa using h))
      (fun y h => he a ha 0 y (by simpa using h)) q hq
  specialize sec chart
  have tors : ∃ s : A →+ E, (∀ a, p (s a) = T a) ∧
      ∀ a, a ≠ 0 → ∀ j, c (s a) j = C₀.value active t a 0 j := by
    apply sec
    intro a b ha hb ne op u v hu hv j
    have h := law a b ha hb ne op 0 0 u v (by simpa using hu) (by simpa using hv) j
    have m := prod a b ha hb ne op 0 0 j
    rw [zero_add] at m
    unfold poincareCocycle
    rw [← mul_div_assoc]
    apply (eq_div_iff (mul_ne_zero (nz a ha 0 j) (nz b hb 0 j))).mpr
    rw [m,← mul_assoc,h]
  obtain ⟨s,hs,h0⟩ := tors
  have get := curveBoxShiftFibre a₀ b₀ ha₀ hb₀ ne₀ op₀ i p hex hp T l s hs c
    (C₀.value active t) h0 nz hn he
  suffices ∃ e : L →+ E, (∀ z, p (e z) = l z) ∧
      ∀ a, a ≠ 0 → ∀ z j, c (s a + e z) j = C₀.value active t a z j from
    ⟨s,this.choose,hs,this.choose_spec⟩
  apply get
  intro a b ha hb ne op z w u v hu hv cu cv j
  have m := prod a b ha hb ne op z w j
  have h := law a b ha hb ne op z w u v hu hv j
  have nf := (mul_ne_zero_iff.mp (m ▸ mul_ne_zero (nz a ha z j) (nz b hb w j) :
    C₀.factor active t a b z w j * C₀.value active t (a+b) (z+w) j ≠ 0)).1
  rw [cu,cv,m,mul_comm (C₀.factor active t a b z w j)] at h
  exact mul_right_cancel₀ nf h

end Q484.JointCrystal.CurveBoxShiftData
