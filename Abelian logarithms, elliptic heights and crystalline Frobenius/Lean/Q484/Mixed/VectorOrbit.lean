import Q484.Mixed.VectorPoints
import Q484.Mixed.VectorKernel
import Q484.Mixed.Residue
import Q484.Readout.Kummer

namespace Q484.Mixed
open Q484.Geometry Q484.Readout
open scoped CategoryTheory.MonObj

variable {K L : Type} [Field K] [Field L] [Algebra K L] [CharZero L]
  {A : AbelianVariety K} (E : VectorExtension A) (T : Type)

theorem vectorProduct_unique {N : ℕ} (hN : N ≠ 0)
    {x y : vectorPoints E T L} (hm : N • x = N • y)
    (hp : vectorProject E T x = vectorProject E T y) : x = y := by
  apply Prod.ext
  · exact vector_project_injective E hN (x := x.1) (y := y.1)
      (congrArg Prod.fst hm) (congrArg Prod.fst hp)
  · exact congrArg (fun z : productPoints A T L => z.2) hp

/-- The input translation acts on the semiabelian quotient. Uniqueness
of division with prescribed projection lifts it to the vector extension. -/
theorem vector_orbit {J : Type} {N ℓ c : ℕ} [NeZero N] [Fact ℓ.Prime]
    (hd : ℓ ∣ N) (hc : c.Coprime ℓ)
    (R : E.points × Additive (T → Kˣ))
    (Q : vectorPoints E T L) (hQ : N • Q = vectorMarked E T R)
    (label : (J → ZMod N) →+ vectorPoints E T L)
    (remond : ∀ t : productPoints A T L, N • t = 0 → ∃ σ : L ≃ₐ[K] L,
      (∀ y : productPoints A T L, N • y = 0 → act A T σ y = y) ∧
      act A T σ (vectorProject E T Q) = vectorProject E T Q + c • t)
    (u : J → ZMod ℓ) :
    ∃ σ : L ≃ₐ[K] L, ∃ v : J → ZMod N,
      ∀ (x : ℕ) (w : J → ZMod N) (S : J → J → ZMod N),
        vectorAct E T σ (x • Q + label w) = x • Q + label (w + x • v) ∧
        (∀ i, vectorAct E T σ (label (S i)) = label (S i)) ∧
        residueRow hd x (w + x • v) S = coordinateShear u (residueRow hd x w S) := by
  obtain ⟨b, hb⟩ := scaled_residue_lift hd hc u
  have tors := kummer_label_torsion label
  obtain ⟨σ, fixed, move⟩ := remond (vectorProject E T (label b))
    (by rw [← map_nsmul, tors, map_zero])
  have stable (w : J → ZMod N) : vectorAct E T σ (label w) = label w := by
    apply vectorProduct_unique E T (NeZero.ne N)
    · rw [← map_nsmul, tors, map_zero]
    · rw [vectorProject_act, fixed _ (by rw [← map_nsmul, tors, map_zero])]
  have shift : vectorAct E T σ Q = Q + label (c • b) := by
    apply vectorProduct_unique E T (NeZero.ne N)
    · have he : N • (Q + label (c • b)) = N • Q + N • label (c • b) :=
        smul_add N Q _
      rw [he, ← map_nsmul, hQ, vectorAct_marked, tors, add_zero]
    · rw [vectorProject_act, move, map_add, map_nsmul, map_nsmul]
  refine ⟨σ, c • b, ?_⟩
  intro x w S
  refine ⟨?_, fun i => stable _, residueRow_shear hd hb x w S⟩
  have he : x • (Q + label (c • b)) = x • Q + x • label (c • b) := smul_add x Q _
  rw [map_add, map_nsmul, shift, stable, he, map_add, map_nsmul label x]
  ac_rfl

end Q484.Mixed
