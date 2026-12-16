import Q484.Mixed.ReceiveEquiv
import Q484.Mixed.WaveTransport

namespace Q484.Mixed
open Q484.Division NumberField IsDedekindDomain Q484.Local MvPolynomial

theorem receive_waves {K F L V X H : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [NormedField L] [CompleteSpace L] [Algebra K L]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (v : ↥(primesOverFinset place (𝓞 F))) (σ : F →ₐ[K] L)
    (hn : ‖(p : L)‖ = (p : ℝ)⁻¹)
    (hc : ∀ x : F, ‖σ x‖ ≤ 1 → (vPrime (NeZero.ne place) v).valuation F x ≤ 1)
    (point : V → closureField σ) (M : H → Matrix X X (closureField σ))
    (raw : H → Matrix X X (MvPolynomial V F)) (π : Equiv.Perm X)
    (δ B : ℝ)
    (hb : ∀ u i j, ‖(M u - ((waveShear π (raw u)).map
      (MvPolynomial.map (closureFieldMap σ).toRingHom)).map (eval point)) i j‖ ≤ δ ∧
      ‖M u i j‖ ≤ B) :
    ∃ e : receiveField F p place v ≃+* closureField σ, Isometry e ∧
      (∀ a : F, e (algebraMap F (receiveField F p place v) a) = closureFieldMap σ a) ∧
    ∃ x : V → receiveField F p place v, e ∘ x = point ∧
    ∃ original : H → Matrix X X (receiveField F p place v),
      (∀ u, (original u).map e = M u) ∧
      ∀ u i j, ‖(original u - ((waveShear π (raw u)).map
        (MvPolynomial.map (algebraMap F (receiveField F p place v)))).map (eval x)) i j‖ ≤ δ ∧
        ‖original u i j‖ ≤ B := by
  obtain ⟨e,he,ha⟩ := receiveEquiv p place v σ hn hc
  let x := e.symm ∘ point
  have hx : e ∘ x = point := funext fun _ => e.apply_symm_apply _
  let original := fun u => (M u).map e.symm
  have ho : ∀ u, (original u).map e = M u := by
    intro u
    apply Matrix.ext
    intro i j
    exact e.apply_symm_apply _
  refine ⟨e,he,ha,x,hx,original,ho,?_⟩
  have hnorm (a : receiveField F p place v) : ‖e a‖ = ‖a‖ := by
    simpa only [map_zero,dist_zero_right] using he.dist_eq a 0
  have hmap : e.toRingHom.comp (algebraMap F (receiveField F p place v)) =
      (closureFieldMap σ).toRingHom := RingHom.ext ha
  have hp (P : MvPolynomial V F) :
      e (eval x (MvPolynomial.map (algebraMap F (receiveField F p place v)) P)) =
      eval point (MvPolynomial.map (closureFieldMap σ).toRingHom P) := by
    change e.toRingHom _ = _
    rw [eval_map, eval_map, eval₂_comp_left, hmap]
    exact congrArg (fun y => eval₂ (closureFieldMap σ).toRingHom y P) hx
  intro u i j
  have heq : e (original u i j) = M u i j := congrArg (fun Z => Z i j) (ho u)
  constructor
  · rw [← hnorm, Matrix.sub_apply, map_sub, heq, Matrix.map_apply, Matrix.map_apply, hp]
    exact (hb u i j).1
  · rw [← hnorm, heq]
    exact (hb u i j).2

end Q484.Mixed

