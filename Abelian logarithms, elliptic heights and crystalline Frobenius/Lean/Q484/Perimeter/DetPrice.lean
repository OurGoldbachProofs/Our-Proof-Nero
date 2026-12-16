import Q484.Perimeter.DetSaving
import Q484.Tensor.ProbeTargetData

namespace Q484.Perimeter
open Q484.Spectral Q484.Tensor Real Filter Topology
open scoped Classical

private theorem binaryPairValue (Q : OrdinarySystem Bool) :
    Q.value (fun _ => ZMod 2) (fun x => wireEnd (x false) (x true)) = 2 := by
  let e : Fin 2 ≃ ZMod 2 := Fintype.equivOfCardEq (by rw [ZMod.card, Fintype.card_fin])
  have h := Q.relabel (D := fun _ => Fin 2) (E := fun _ => ZMod 2)
    (fun _ => e) (fun x => wireEnd (x false) (x true))
  have he : (fun x : Bool → Fin 2 => wireEnd (e (x false)) (e (x true))) =
      (fun x => ((1 : Matrix (Fin 2) (Fin 2) ℝ) (x false) (x true) : ℂ)) := by
    funext x
    simp [wireEnd, Matrix.one_apply, apply_ite]
  rw [he, twoSite_rank] at h
  simpa using h.symm

/-- Ordinary normalization on any two terminals a distance two apart,
in particular the points -1 and 1 on the modular line. -/
theorem two_site_price (T : ImageTarget) (data : ProbeTargetData T)
    (a b : T.Y) (hab : T.dist a b = 2) {d : ℕ}
    (C : Matrix (Fin d) (Fin d) ℝ) (hr : 0 < C.rank) :
    T.cost Bool (fun i => if i then b else a) (fun _ => Fin d)
      (fun x => (C (x false) (x true) : ℂ)) = 2 * (log (C.rank : ℝ) / log 2) := by
  have hne : a ≠ b := by
    rintro rfl
    rw [data.self] at hab
    norm_num at hab
  obtain ⟨Q,t,_,hv,_⟩ := data.ordinary.normal Bool (fun i => if i then b else a)
  have hw := data.wire a b hne
  have hx : (fun x : Bool → ZMod 2 => wireEnd (x false) (x true)) ≠ 0 := by
    intro h
    have e := congrFun h (fun _ => 0)
    simp [wireEnd] at e
  rw [hv _ _ hx, binaryPairValue, div_self (log_pos (by norm_num : (1:ℝ) < 2)).ne',
    mul_one, hab] at hw
  have hc : (fun x : Bool → Fin d => (C (x false) (x true) : ℂ)) ≠ 0 := by
    intro h
    have hz : C = 0 := by
      ext i j
      have he := congrFun h (fun u => if u then j else i)
      simpa using he
    simp [hz] at hr
  rw [hv _ _ hc, twoSite_rank, hw]

end Q484.Perimeter

#print axioms Q484.Perimeter.two_site_price
