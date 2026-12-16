import Mathlib

/-! Q484, lines 1304–1317. The acting group can be the absolute Galois
group. All point operations below are in the geometric point group. -/

namespace Q484.Readout

variable {G A ι : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]
variable {N ℓ : ℕ}

theorem kummer_division_down (hd : ℓ ∣ N) {Q R : A} (hQ : N • Q = R) :
    ℓ • ((N / ℓ) • Q) = R := by
  rw [← mul_nsmul, Nat.div_mul_cancel hd, hQ]

private theorem kummer_action_multiple (σ : G) (n : ℕ) (Q : A) :
    σ • (n • Q) = n • (σ • Q) := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, smul_add, ih, succ_nsmul]

theorem kummer_difference_torsion (σ : G) {Q R : A} (hQ : N • Q = R)
    (hR : σ • R = R) : N • (σ • Q - Q) = 0 := by
  rw [smul_sub, ← kummer_action_multiple, hQ, hR, sub_self]

/-- Compatibility on integer representatives comes from using the same
period basis at both levels (lines 223–232). -/
theorem kummer_label_cast [NeZero N] (hd : ℓ ∣ N)
    (label : (ι → ZMod N) →+ A) (smallLabel : (ι → ZMod ℓ) →+ A)
    (hbasis : ∀ a : ι → ℕ, (N / ℓ) • label (fun i => (a i : ZMod N)) =
      smallLabel (fun i => (a i : ZMod ℓ))) (v : ι → ZMod N) :
    (N / ℓ) • label v = smallLabel (fun i => ZMod.castHom hd (ZMod ℓ) (v i)) := by
  have hlift : (fun i => ((v i).val : ZMod N)) = v := by
    funext i
    exact ZMod.natCast_zmod_val (v i)
  have hcast : (fun i => ZMod.castHom hd (ZMod ℓ) (v i)) =
      (fun i => ((v i).val : ZMod ℓ)) := by
    funext i
    exact (congrArg (ZMod.castHom hd (ZMod ℓ)) (congrFun hlift i)).symm.trans
      (map_natCast _ _)
  rw [hcast, ← hbasis (fun i => (v i).val), hlift]

theorem kummer_label_torsion (label : (ι → ZMod N) →+ A) (u : ι → ZMod N) :
    N • label u = 0 := by
  rw [← map_nsmul]
  have hu : N • u = 0 := by
    funext i
    change N • u i = (0 : ZMod N)
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  rw [hu, map_zero]

/-- The orbit premise is the pointwise consequence of Bertrand, Theorem 5.2
and (i), p. 19, for the chosen sufficiently large prime. The labelling
premises concern the period coordinates of the grid. -/
theorem kummer_label_reduction [NeZero N] (hd : ℓ ∣ N) {Q R : A}
    (hQ : N • Q = R) (hR : ∀ σ : G, σ • R = R)
    (label : (ι → ZMod N) →+ A) (smallLabel : (ι → ZMod ℓ) →+ A)
    (hsurj : ∀ t : A, N • t = 0 → ∃ v, label v = t)
    (hinj : Function.Injective smallLabel)
    (hbasis : ∀ a : ι → ℕ, (N / ℓ) • label (fun i => (a i : ZMod N)) =
      smallLabel (fun i => (a i : ZMod ℓ)))
    (horbit : ∀ P : A, ℓ • P = R → ∀ t : A, ℓ • t = 0 →
      ∃ σ : G, (∀ y : A, N • y = 0 → σ • y = y) ∧ σ • P = P + t) :
    ∀ u : ι → ZMod ℓ, ∃ σ : G, (∀ y : A, N • y = 0 → σ • y = y) ∧
      ∃ v : ι → ZMod N, σ • Q - Q = label v ∧
        (fun i => ZMod.castHom hd (ZMod ℓ) (v i)) = u := by
  intro u
  obtain ⟨σ, hfix, hmove⟩ := horbit _ (kummer_division_down hd hQ) _
    (kummer_label_torsion smallLabel u)
  obtain ⟨v, hv⟩ := hsurj _ (kummer_difference_torsion σ hQ (hR σ))
  refine ⟨σ, hfix, v, hv.symm, hinj ?_⟩
  rw [← kummer_label_cast hd label smallLabel hbasis v, hv, smul_sub,
    ← kummer_action_multiple, hmove, add_comm, add_sub_cancel_right]

/-- The same element acts on every row and every torsion column. -/
theorem kummer_row_action (σ : G) (Q : A) (label : (ι → ZMod N) →+ A)
    (hfix : ∀ y : A, N • y = 0 → σ • y = y)
    {v : ι → ZMod N} (hv : σ • Q - Q = label v)
    (j : ℕ) (w : ι → ZMod N) (S : ι → ι → ZMod N) :
    σ • (j • Q + label w) = j • Q + label (w + j • v) ∧
      ∀ i, σ • label (S i) = label (S i) := by
  have htors := kummer_label_torsion label
  refine ⟨?_, fun i => hfix _ (htors _)⟩
  rw [smul_add, kummer_action_multiple, hfix _ (htors w),
    sub_eq_iff_eq_add.mp hv, smul_add, map_add, map_nsmul]
  ac_rfl

end Q484.Readout
