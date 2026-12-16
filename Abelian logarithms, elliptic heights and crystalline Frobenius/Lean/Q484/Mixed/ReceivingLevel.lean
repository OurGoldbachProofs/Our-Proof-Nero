import Q484.Mixed.ReceivingVectorRows
import Q484.Mixed.AvailFromLabels
import Q484.Mixed.AvailComponents
import Q484.Mixed.MarkedRows

open CategoryTheory AlgebraicGeometry NormedSpace
open scoped CategoryTheory.MonObj
namespace Q484.Mixed
open Q484.Geometry Q484.Readout Q484.Division

set_option maxHeartbeats 1600000 in
theorem receiving_level {K Ω L I T : Type} [Field K] [Field Ω] [NontriviallyNormedField L]
    [CharZero L] [Algebra K Ω] [Algebra K L] [Algebra Ω L] [IsScalarTower K Ω L]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    [CharZero Ω] [IsAlgClosed Ω] [Fintype I] [Fintype T]
    {A : AbelianVariety K} (E : VectorExtension A) (hM : A.MilneFiniteFlat)
    (R : E.points × Additive (T → Kˣ)) (D : IntermediateField K Ω)
    (expE : (I → ℂ) →+ fieldRows E.total ℂ) (onto : Function.Surjective expE)
    (ker : ∀ z, expE z = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    {N : ℕ} [NeZero N] (Q : vectorPoints E T D) (hQ : N • Q = vectorMarked E T R)
    (label : (I ⊕ T → ZMod N) →+ vectorPoints E T D)
    (hl : ∀ w, vectorEmbedding E T (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ)
      (vectorTower E T D Ω (label w)) = periodValue (complexProductExp expE) N w)
    (hi : Function.Injective label) (ho : ∀ y, N • y = 0 → ∃ w, label w = y)
    (expA : (I → L) → E.ambientPoints L) (v : I → L) (w : T → L)
    {p : ℕ} (hp : ¬ p ∣ N)
    (hs : ∀ n : ℕ, ¬ p ∣ n → ∃ z : vectorPoints E T L,
      n • z = vectorMarked E T R ∧ ∀ j : ℕ,
      (j • z).1 = expA (((j : L) / (n : L)) • v) ∧
      ∀ i, ((j • z).2.toMul i : L) = exp (((j : L) / (n : L)) * w i)) :
    ∃ z : vectorPoints E T L, N • z = vectorMarked E T R ∧
      (∀ j : ℕ, (j • z).1 = expA (((j : L) / (N : L)) • v) ∧
        ∀ i, ((j • z).2.toMul i : L) = exp (((j : L) / (N : L)) * w i)) ∧
    ∀ σ : D →ₐ[K] L, ∃ b : I ⊕ T → ZMod N,
      (∀ j : ℕ, Function.Bijective (fun x => x + j • b)) ∧
      (∀ (j : ℕ) x,
        receivingVector E T σ (j • Q + label x) =
          j • z + receivingVector E T σ (label (x + j • b)) ∧
        ∀ (ℓ : ℕ) [Fact ℓ.Prime] (hd : ℓ ∣ N) (S : (I ⊕ T) → (I ⊕ T) → ZMod N),
          residueRow hd j (x + j • b) S =
            coordinateShear (fun i => ZMod.castHom hd (ZMod ℓ) (b i))
              (residueRow hd j x S)) ∧
      ∀ (j : ℕ) (Y : vectorPoints E T L), N • Y = j • vectorMarked E T R →
        ∃! x, Y = j • z + receivingVector E T σ (label x) := by
  obtain ⟨z,hz,hr⟩ := hs N hp
  obtain ⟨fin,avail,availμ⟩ := avail_components E T D label
    (avail_from_labels E D expE onto ker label hl)
  exact ⟨z,hz,hr,fun σ => receiving_vector_rows E T Ω hM (NeZero.pos N) avail availμ σ
    R Q hQ label hi ho z hz⟩

end Q484.Mixed
