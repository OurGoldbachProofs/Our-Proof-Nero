import Q484.Mixed.FiniteGrid
import Q484.Readout.GaloisOrdered

namespace Q484.Mixed
open Q484.Readout Q484.Main Q484.Geometry
open scoped CategoryTheory.MonObj
noncomputable section

variable {K F : Type} [Field K] [Field F] [Algebra K F] {A : AbelianVariety K}
    (E : VectorExtension A) (T : Type)

@[instance_reducible] def vectorAction (F : Type) [Field F] [Algebra K F] :
    DistribMulAction (F ≃ₐ[K] F) (vectorPoints E T F) where
  smul σ x := vectorAct E T σ x
  one_smul x := by
    apply Prod.ext
    · exact one_smul (F ≃ₐ[K] F) x.1
    · rfl
  mul_smul σ τ x := by
    apply Prod.ext
    · exact mul_smul σ τ x.1
    · rfl
  smul_zero σ := map_zero (vectorAct E T σ)
  smul_add σ x y := map_add (vectorAct E T σ) x y

variable {I : Type} [Fintype I] [DecidableEq I] {N ℓ : ℕ} [NeZero N] [Fact ℓ.Prime]

theorem ordered_grid (hd : ℓ ∣ N) (label : (I → ZMod N) →+ vectorPoints E T F)
    (hi : Function.Injective label)
    (ho : ∀ t, N • t = 0 → ∃ v, label v = t)
    (Q : vectorPoints E T F) (hQ : ∀ g : F ≃ₐ[K] F, vectorAct E T g (N • Q) = N • Q)
    (b : I → ℤ)
    (orbit : ∃ g : F ≃ₐ[K] F, ∃ v : I → ZMod N,
      ∀ (x : ℕ) (w : I → ZMod N) (S : I → I → ZMod N),
        vectorAct E T g (x • Q + label w) = x • Q + label (w + x • v) ∧
        (∀ i, vectorAct E T g (label (S i)) = label (S i)) ∧
        residueRow hd x (w + x • v) S =
          coordinateShear (fun i => (b i : ZMod ℓ)) (residueRow hd x w S)) :
    letI := vectorAction E T F
    ∃ g : F ≃ₐ[K] F, ∀ k : ℕ, ∀ z : (Fin k → Letter I) → ZMod ℓ,
      galOrdered hd label hi ho Q hQ k g z =
        ((intTensorShear k b).map (Int.castRingHom (ZMod ℓ))).mulVec z := by
  letI := vectorAction E T F
  obtain ⟨g, v, action⟩ := orbit
  have fixed (w : I → ZMod N) : vectorAct E T g (label w) = label w := by
    simpa using (action 0 w 0).1
  have move : vectorAct E T g Q - Q = label v := by
    rw [sub_eq_iff_eq_add, add_comm]
    simpa using (action 1 0 0).1
  have red : (fun i => ZMod.castHom hd (ZMod ℓ) (v i)) = fun i => (b i : ZMod ℓ) := by
    have h := (action 1 0 0).2.2
    unfold residueRow at h
    rw [coordinateShear_apply] at h
    have e := congrArg Prod.snd (blockCoordinates.injective h)
    funext i
    simpa using congrFun (congrArg Prod.fst e) i
  exact ⟨g, galOrdered_shear hd label hi ho Q hQ g v fixed move b red⟩

end
end Q484.Mixed

