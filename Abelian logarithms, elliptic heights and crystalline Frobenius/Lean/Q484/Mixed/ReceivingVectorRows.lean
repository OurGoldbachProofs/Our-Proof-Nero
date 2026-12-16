import Q484.Mixed.ReceivingVector
import Q484.Mixed.DiskShift

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Mixed
open Q484.Geometry Q484.Readout Q484.Division
variable {K D L : Type} [Field K] [Field D] [Field L]
    [Algebra K D] [Algebra K L] {A : AbelianVariety K} (E : VectorExtension A)
    (T : Type) (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra Ω L] [IsScalarTower K Ω L]
    [IsAlgClosed Ω] [CharZero Ω] [CharZero L] [Algebra D Ω] [IsScalarTower K D Ω]
    {N : ℕ} {I : Type}

theorem receiving_vector_rows [Finite {b : E.ambientPoints Ω // N • b = 0}]
    (hM : A.MilneFiniteFlat) (hn : 0 < N)
    (avail : ∀ b : E.ambientPoints Ω, N • b = 0 →
      ∃ a : E.ambientPoints D, towerPoints K D Ω E.total a = b)
    (availμ : Nonempty T → ∀ b : Ω, b ^ N = 1 → ∃ a : D, algebraMap D Ω a = b)
    (σ : D →ₐ[K] L) (R : E.points × Additive (T → Kˣ))
    (Q : vectorPoints E T D) (hQ : N • Q = vectorMarked E T R)
    (label : (I → ZMod N) →+ vectorPoints E T D) (hi : Function.Injective label)
    (ho : ∀ y, N • y = 0 → ∃ w, label w = y)
    (z : vectorPoints E T L) (hz : N • z = vectorMarked E T R) :
    ∃ b : I → ZMod N,
      (∀ j : ℕ, Function.Bijective (fun w => w + j • b)) ∧
      (∀ (j : ℕ) w,
        receivingVector E T σ (j • Q + label w) =
          j • z + receivingVector E T σ (label (w + j • b)) ∧
        ∀ (ℓ : ℕ) [Fact ℓ.Prime] (hd : ℓ ∣ N) (S : I → I → ZMod N),
          residueRow hd j (w + j • b) S =
            coordinateShear (fun i => ZMod.castHom hd (ZMod ℓ) (b i))
              (residueRow hd j w S)) ∧
      ∀ (j : ℕ) (Y : vectorPoints E T L), N • Y = j • vectorMarked E T R →
        ∃! x, Y = j • z + receivingVector E T σ (label x) := by
  have inj := receivingVector_injective E T σ
  have full : ∀ y : vectorPoints E T L, N • y = 0 →
      ∃ v, receivingVector E T σ (label v) = y := by
    intro y hy
    obtain ⟨a,rfl⟩ := receivingVector_torsion E T Ω hM hn avail availμ σ y hy
    obtain ⟨v,rfl⟩ := ho a (inj (by rw [map_nsmul, hy, map_zero]))
    exact ⟨v,rfl⟩
  obtain ⟨b,hb⟩ := disk_shift (receivingVector E T σ) Q label full (AddMonoidHom.id _) z
    (by rw [← map_nsmul,hQ,receivingVector_marked,AddMonoidHom.id_apply,hz])
  refine ⟨b,fun j => (Equiv.addRight (j • b)).bijective,hb,?_⟩
  intro j Y hY
  obtain ⟨x,hx⟩ := full (Y - j • z) (by rw [smul_sub N Y (j • z),hY,smul_comm N j z,hz,sub_self])
  refine ⟨x,?_,?_⟩
  · change Y = j • z + receivingVector E T σ (label x)
    rw [hx]
    abel
  intro y hy
  change Y = j • z + receivingVector E T σ (label y) at hy
  apply hi
  apply inj
  rw [hx,hy]
  abel

end Q484.Mixed


