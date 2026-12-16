import Q484.Crystal.TraceZetaDerivative

namespace Q484.Crystal

theorem trace_zeta_domain (X : ℂ → ℂ) (S : Set ℂ) (hs : IsOpen S)
    (hc : (Sᶜ : Set ℂ).Countable) (hd : DifferentiableOn ℂ X S) (w : ℂ) :
    IsOpen {z ∈ S | X z ≠ X w} ∧ IsPreconnected {z ∈ S | X z ≠ X w} := by
  constructor
  · exact hd.continuousOn.isOpen_inter_preimage hs
      (isClosed_singleton (x := X w)).isOpen_compl
  have connected : IsPreconnected S := by
    simpa only [compl_compl] using (hc.isConnected_compl_of_one_lt_rank (by simp)).2
  rcases (hd.analyticOnNhd hs).eqOn_or_eventually_ne_of_preconnected
      (analyticOnNhd_const (v := X w)) connected with h | h
  · have he : {z ∈ S | X z ≠ X w} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hz => hz.2 (h hz.1)
    rw [he]
    exact isPreconnected_empty
  · have discrete : IsDiscrete ({z | X z = X w} ∩ S) :=
      isDiscrete_of_codiscreteWithin (s := {z | X z = X w}) h
    let _ := isDiscrete_iff_discreteTopology.mp discrete
    have fibre : ({z | X z = X w} ∩ S).Countable :=
      Set.countable_coe_iff.mp (countable_of_Lindelof_of_discrete (X := ↥({z | X z = X w} ∩ S)))
    have exceptions : ({z ∈ S | X z ≠ X w}ᶜ : Set ℂ).Countable := by
      refine (hc.union fibre).mono ?_
      intro t ht
      by_cases hts : t ∈ S
      · exact Or.inr ⟨Classical.byContradiction fun hn => ht ⟨hts,hn⟩,hts⟩
      · exact Or.inl hts
    simpa only [compl_compl] using
      (exceptions.isConnected_compl_of_one_lt_rank (by simp)).2

variable (A B : ℂ) (X Y ζ : ℂ → ℂ) (S : Set ℂ)
    (curve : ∀ z ∈ S, (Y z)^2 = 4*(X z)^3-A*X z-B)
    (dx : ∀ z ∈ S, HasDerivAt X (Y z) z)
    (dy : ∀ z ∈ S, HasDerivAt Y (6*(X z)^2-A/2) z)
    (dz : ∀ z ∈ S, HasDerivAt ζ (-X z) z)
    (add : ∀ z ∈ S, ∀ w ∈ S, X z ≠ X w → z+w ∈ S ∧
      X (z+w) = ((Y z-Y w)/(2*(X z-X w)))^2 - X z - X w)
    (domain : ∀ w ∈ S, IsOpen {z ∈ S | X z ≠ X w} ∧
      IsPreconnected {z ∈ S | X z ≠ X w})

include curve dx dy dz add domain

theorem trace_zeta_constant :
    ∀ w ∈ S, ∀ z ∈ S, ∀ u ∈ S, X z ≠ X w → X u ≠ X w →
      traceZetaError X Y ζ z w = traceZetaError X Y ζ u w := by
  intro w sw z sz u su hzw huw
  have hd (t : ℂ) (ht : t ∈ {a ∈ S | X a ≠ X w}) :
      HasDerivAt (fun a => traceZetaError X Y ζ a w) 0 t := by
    obtain ⟨hs,he⟩ := add t ht.1 w sw ht.2
    exact trace_zeta_error_derivative A B X Y ζ t w (curve t ht.1) (curve w sw)
      ht.2 (dx t ht.1) (dy t ht.1) (dz t ht.1) (dz _ hs) he
  exact (domain w sw).1.is_const_of_deriv_eq_zero (domain w sw).2
    (f := fun a => traceZetaError X Y ζ a w)
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun {t} ht => (hd t ht).deriv) (x := z) (y := u) ⟨sz,hzw⟩ ⟨su,huw⟩

theorem trace_zeta_connected (stable : ∀ z ∈ S, -z ∈ S)
    (hx : ∀ z ∈ S, X (-z) = X z) (hy : ∀ z ∈ S, Y (-z) = -Y z)
    (hz : ∀ z ∈ S, ζ (-z) = -ζ z)
    (z w : ℂ) (sz : z ∈ S) (sw : w ∈ S) (sep : X z ≠ X w) :
    ζ (z+w) - ζ z - ζ w = (Y z - Y w)/(2*(X z - X w)) := by
  classical
  let Z := fun t : ℂ => if t ∈ S then ζ t else 0
  have agree (t : ℂ) (ht : t ∈ S) : Z t = ζ t := ite_eq_left ht
  have odd : ∀ t, Z (-t) = -Z t := by
    intro t
    by_cases ht : t ∈ S
    · rw [agree _ (stable _ ht), agree _ ht, hz t ht]
    · have hn : -t ∉ S := fun h => ht (by simpa using stable _ h)
      simp [Z,ht,hn]
  have err (t : ℂ) (ht : t ∈ S) (v : ℂ) (hv : v ∈ S) (h : X t ≠ X v) :
      traceZetaError X Y Z t v = traceZetaError X Y ζ t v := by
    unfold traceZetaError
    rw [agree _ (add t ht v hv h).1, agree _ ht, agree _ hv]
  rw [← agree _ (add z sz w sw sep).1, ← agree _ sz, ← agree _ sw]
  refine trace_zeta_odd X Y Z S stable hx hy odd ?_ z w sz sw sep
  intro v hv t ht u hu htv huv
  rw [err t ht v hv htv, err u hu v hv huv]
  exact trace_zeta_constant A B X Y ζ S curve dx dy dz add domain v hv t ht u hu htv huv

end Q484.Crystal
