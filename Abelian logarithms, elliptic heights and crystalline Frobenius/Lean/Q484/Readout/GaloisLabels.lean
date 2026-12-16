import Q484.Readout.FiniteTorsion
import Q484.Readout.ReduceLabel

namespace Q484.Readout
noncomputable section

variable {N ℓ : ℕ} [NeZero N] [Fact ℓ.Prime] {I G E : Type}
  [Fintype I] [DecidableEq I] [Group G] [AddCommGroup E] [DistribMulAction G E]
  (hd : ℓ ∣ N) (label : (I → ZMod N) →+ E) (hinj : Function.Injective label)
  (honto : ∀ t : E, N • t = 0 → ∃ v, label v = t)
  (Q : E) (hQ : ∀ g : G, g • (N • Q) = N • Q)

def galLinear (g : G) : (I → ZMod ℓ) →ₗ[ZMod ℓ] (I → ZMod ℓ) :=
  reduceLabel hd (torsionAction label hinj honto g)

def galShift (g : G) : I → ZMod ℓ :=
  fun i => ZMod.castHom hd (ZMod ℓ) (shiftLabel label honto Q hQ g i)

theorem label_representative (w : I → ZMod ℓ) :
    ∃ v : I → ZMod N, (fun i => ZMod.castHom hd (ZMod ℓ) (v i)) = w := by
  refine ⟨fun i => ((w i).val : ZMod N), ?_⟩
  funext i
  rw [map_natCast, ZMod.natCast_zmod_val]

theorem galLinear_mul (g h : G) (w : I → ZMod ℓ) :
    galLinear hd label hinj honto (g*h) w =
      galLinear hd label hinj honto g (galLinear hd label hinj honto h w) := by
  obtain ⟨v, rfl⟩ := label_representative hd w
  have he : torsionAction label hinj honto (g*h) v =
      torsionAction label hinj honto g (torsionAction label hinj honto h v) := by
    apply hinj
    rw [label_torsionAction, label_torsionAction, label_torsionAction, mul_smul]
  simp only [galLinear, reduceLabel_apply, he]

theorem galLinear_fixed (g : G) (h : ∀ v, g • label v = label v) (w : I → ZMod ℓ) :
    galLinear hd label hinj honto g w = w := by
  obtain ⟨v, rfl⟩ := label_representative hd w
  have he : torsionAction label hinj honto g v = v := by
    apply hinj
    rw [label_torsionAction, h]
  simp only [galLinear, reduceLabel_apply, he]

theorem galLinear_one (w : I → ZMod ℓ) :
    galLinear hd label hinj honto (1 : G) w = w :=
  galLinear_fixed hd label hinj honto 1 (fun _ => one_smul _ _) w

include hinj in
theorem galShift_mul (g h : G) :
    galShift hd label honto Q hQ (g*h) =
      galShift hd label honto Q hQ g + galLinear hd label hinj honto g
        (galShift hd label honto Q hQ h) := by
  have he : shiftLabel label honto Q hQ (g*h) =
      shiftLabel label honto Q hQ g +
      torsionAction label hinj honto g (shiftLabel label honto Q hQ h) := by
    apply hinj
    rw [map_add, label_shiftLabel, label_shiftLabel, label_torsionAction, label_shiftLabel,
      mul_smul, smul_sub]
    abel
  unfold galShift galLinear
  rw [reduceLabel_apply, he]
  funext i
  rw [Pi.add_apply, map_add, Pi.add_apply]

end
end Q484.Readout

