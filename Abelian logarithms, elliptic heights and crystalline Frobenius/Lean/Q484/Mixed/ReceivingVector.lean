import Q484.Division.ReceivingRows
import Q484.Mixed.VectorPoints
import Q484.Mixed.ReceivingTorus

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Mixed
open Q484.Geometry Q484.Readout Q484.Division
noncomputable section

variable {K D L : Type} [Field K] [Field D] [Field L]
    [Algebra K D] [Algebra K L] {A : AbelianVariety K} (E : VectorExtension A)
    (T : Type)

def receivingVector (σ : D →ₐ[K] L) : vectorPoints E T D →+ vectorPoints E T L where
  toFun x := (receivingPoints E σ x.1, Additive.ofMul
    (fun i => Units.map σ.toRingHom.toMonoidHom (x.2.toMul i)))
  map_zero' := by
    apply Prod.ext
    · exact map_zero (receivingPoints E σ)
    · apply Additive.toMul.injective
      funext i
      exact map_one (Units.map σ.toRingHom.toMonoidHom)
  map_add' x y := by
    apply Prod.ext
    · exact map_add (receivingPoints E σ) x.1 y.1
    · apply Additive.toMul.injective
      funext i
      exact map_mul (Units.map σ.toRingHom.toMonoidHom) _ _

theorem receivingVector_injective (σ : D →ₐ[K] L) :
    Function.Injective (receivingVector E T σ) := by
  intro x y h
  apply Prod.ext
  · exact receivingPoints_injective E σ (congrArg Prod.fst h)
  · apply Additive.toMul.injective
    funext i
    apply Units.ext
    apply σ.injective
    exact congrArg (fun z : vectorPoints E T L => ((z.2.toMul i : Lˣ) : L)) h

theorem receivingVector_marked (σ : D →ₐ[K] L) (R : E.points × Additive (T → Kˣ)) :
    receivingVector E T σ (vectorMarked E T R) = vectorMarked E T R := by
  apply Prod.ext
  · exact restrict_base E (receivingArrow σ) R.1
  · apply Additive.toMul.injective
    funext i
    apply Units.ext
    exact σ.commutes _

private theorem finite_transfer {X Y : Type*} [Finite X] (f g : X → Y)
    (hg : Function.Injective g) (h : ∀ x, ∃ a, f a = g x) (a : X) : ∃ x, g x = f a := by
  choose e he using h
  have hi : Function.Injective e := fun x y hxy =>
    hg ((he x).symm.trans ((congrArg f hxy).trans (he y)))
  obtain ⟨x, hx⟩ := Finite.surjective_of_injective hi a
  exact ⟨x, (he x).symm.trans (congrArg f hx)⟩

variable (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra Ω L] [IsScalarTower K Ω L]
    [IsAlgClosed Ω] [CharZero Ω] [CharZero L] [Algebra D Ω] [IsScalarTower K D Ω]
    {N : ℕ}

/-- The receiving embedding may differ from the composite through Ω. On
vector torsion the two images coincide by finiteness. -/
theorem receivingVector_torsion [Finite {b : E.ambientPoints Ω // N • b = 0}]
    (hM : A.MilneFiniteFlat) (hn : 0 < N)
    (avail : ∀ b : E.ambientPoints Ω, N • b = 0 →
      ∃ a : E.ambientPoints D, towerPoints K D Ω E.total a = b)
    (availμ : Nonempty T → ∀ b : Ω, b ^ N = 1 → ∃ a : D, algebraMap D Ω a = b)
    (σ : D →ₐ[K] L) (y : vectorPoints E T L) (hy : N • y = 0) :
    ∃ x, receivingVector E T σ x = y := by
  let X := {a : E.ambientPoints D // N • a = 0}
  let j : X → {b : E.ambientPoints Ω // N • b = 0} :=
    fun a => ⟨towerPoints K D Ω E.total a.val, by rw [← map_nsmul, a.property, map_zero]⟩
  have : Finite X := Finite.of_injective j (fun _ _ h =>
    Subtype.ext (towerPoints_injective K D Ω E.total (congrArg Subtype.val h)))
  let f := fun a : X => towerPoints K Ω L E.total (j a).val
  let g := fun a : X => receivingPoints E σ a.val
  have hg : Function.Injective g := fun _ _ h => Subtype.ext (receivingPoints_injective E σ h)
  have full (z : E.ambientPoints L) (hz : N • z = 0) : ∃ a : X, f a = z := by
    obtain ⟨b, hb⟩ := receiving_torsion_descends E Ω hM hn z hz
    have ht : N • b = 0 := towerPoints_injective K Ω L E.total
      (by rw [map_nsmul, hb, hz, map_zero])
    obtain ⟨a, ha⟩ := avail b ht
    have hat : N • a = 0 := towerPoints_injective K D Ω E.total
      (by rw [map_nsmul, ha, ht, map_zero])
    exact ⟨⟨a, hat⟩, (congrArg (towerPoints K Ω L E.total) ha).trans hb⟩
  have h (x : X) : ∃ a, f a = g x :=
    full _ (by unfold g; rw [← map_nsmul, x.property, map_zero])
  obtain ⟨a, ha⟩ := full y.1 (congrArg Prod.fst hy)
  obtain ⟨p, hp⟩ := finite_transfer f g hg h a
  have lift : ∃ u : Additive (T → Dˣ), ∀ i, σ (u.toMul i : D) = (y.2.toMul i : L) := by
    by_cases ht : Nonempty T
    · obtain ⟨u, _, hu⟩ := receiving_torus hn (availμ ht) σ y.2 (congrArg Prod.snd hy)
      exact ⟨u, hu⟩
    · exact ⟨0, fun i => (ht ⟨i⟩).elim⟩
  obtain ⟨u, hu⟩ := lift
  refine ⟨(p.val, u), Prod.ext (hp.trans ha) ?_⟩
  apply Additive.toMul.injective
  funext i
  apply Units.ext
  exact hu i

end
end Q484.Mixed
