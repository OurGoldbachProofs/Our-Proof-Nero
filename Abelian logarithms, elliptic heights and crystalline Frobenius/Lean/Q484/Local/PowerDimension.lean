import Q484.Local.EmbeddingDimension
import Q484.Local.IncidenceMap

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Order TopologicalSpace Topology
open scoped ENat

namespace Q484.Local
noncomputable section
variable {K : Type} [Field K]

private theorem splitDimension {P Q : Over (Spec (.of K))} (f : P ⟶ Q) (r : Q ⟶ P)
    (h : f ≫ r = 𝟙 P) : topologicalKrullDim P.left ≤ topologicalKrullDim Q.left := by
  have hr : Function.LeftInverse r.left f.left := fun x =>
    congrArg (fun u : P ⟶ P => u.left x) h
  exact (hr.isEmbedding r.left.continuous f.left.continuous).isInducing.topologicalKrullDim_le

private theorem powerZeroDimension (X Y : Over (Spec (.of K))) :
    topologicalKrullDim (X ⨯ incidencePower (Fin 0) Y).left ≤ topologicalKrullDim X.left := by
  apply splitDimension prod.fst (prod.lift (𝟙 X)
    (Pi.lift (fun i : Fin 0 => Fin.elim0 i) : X ⟶ incidencePower (Fin 0) Y))
  apply prod.hom_ext
  · simp
  · apply Pi.hom_ext
    intro i
    exact Fin.elim0 i

set_option maxHeartbeats 800000 in
private theorem powerSuccDimension (X Y : Over (Spec (.of K))) (k : ℕ) :
    topologicalKrullDim (X ⨯ incidencePower (Fin (k+1)) Y).left ≤
      topologicalKrullDim ((X ⨯ Y) ⨯ incidencePower (Fin k) Y).left := by
  let f : X ⨯ incidencePower (Fin (k+1)) Y ⟶ (X ⨯ Y) ⨯ incidencePower (Fin k) Y :=
    prod.lift (prod.lift prod.fst (prod.snd ≫ Pi.π (fun _ : Fin (k+1) => Y) 0))
      (Pi.lift (fun i : Fin k => prod.snd ≫ Pi.π (fun _ : Fin (k+1) => Y) i.succ))
  let r : (X ⨯ Y) ⨯ incidencePower (Fin k) Y ⟶ X ⨯ incidencePower (Fin (k+1)) Y :=
    prod.lift (prod.fst ≫ prod.fst)
      (Pi.lift (fun i : Fin (k+1) => Fin.cases (motive := fun _ =>
        ((X ⨯ Y) ⨯ incidencePower (Fin k) Y ⟶ Y)) (prod.fst ≫ prod.snd)
          (fun l => prod.snd ≫ Pi.π (fun _ : Fin k => Y) l) i))
  apply splitDimension f r
  apply prod.hom_ext
  · simp [f, r]
  · apply Pi.hom_ext
    intro i
    cases i using Fin.cases <;> simp [f, r]

theorem powerDimension
    (binary : ∀ (X Y : Over (Spec (.of K))) [IsProper X.hom] [IsProper Y.hom]
      (a b : ℕ), topologicalKrullDim X.left ≤ (a : WithBot ℕ∞) →
        topologicalKrullDim Y.left ≤ (b : WithBot ℕ∞) →
        topologicalKrullDim (X ⨯ Y).left ≤ ((a+b : ℕ) : WithBot ℕ∞))
    (X Y : Over (Spec (.of K))) [IsProper X.hom] [IsProper Y.hom]
    (a b k : ℕ) (hx : topologicalKrullDim X.left ≤ (a : WithBot ℕ∞))
    (hy : topologicalKrullDim Y.left ≤ (b : WithBot ℕ∞)) :
    topologicalKrullDim (X ⨯ incidencePower (Fin k) Y).left ≤
      ((a+k*b : ℕ) : WithBot ℕ∞) := by
  induction k generalizing X a with
  | zero => simpa only [zero_mul, add_zero] using (powerZeroDimension X Y).trans hx
  | succ k ih =>
    have : IsProper (X ⨯ Y).hom := by
      have h : (X ⨯ Y).hom = (Over.prodLeftIsoPullback X Y).hom ≫
          pullback.fst X.hom Y.hom ≫ X.hom := by
        rw [← Category.assoc, Over.prodLeftIsoPullback_hom_fst, Over.w]
      rw [h]
      infer_instance
    rw [show a + (k+1)*b = a+b+k*b by ring]
    exact (powerSuccDimension X Y k).trans (ih (X ⨯ Y) (a+b) (binary X Y a b hx hy))

theorem productDimension_of_binary
    (binary : ∀ (X Y : Over (Spec (.of K))) [IsProper X.hom] [IsProper Y.hom]
      (a b : ℕ), topologicalKrullDim X.left ≤ (a : WithBot ℕ∞) →
        topologicalKrullDim Y.left ≤ (b : WithBot ℕ∞) →
        topologicalKrullDim (X ⨯ Y).left ≤ ((a+b : ℕ) : WithBot ℕ∞))
    (X Y Z : Over (Spec (.of K))) [IsProper X.hom] [IsProper Y.hom]
    (i : Y ⟶ Z) [IsClosedImmersion i.left]
    (a b k : ℕ) (hx : topologicalKrullDim X.left ≤ (a : WithBot ℕ∞))
    (hy : topologicalKrullDim (Set.range i.left) ≤ (b : WithBot ℕ∞)) :
    topologicalKrullDim (X ⨯ incidencePower (Fin k) Y).left ≤
      ((a+k*b : ℕ) : WithBot ℕ∞) :=
  powerDimension binary X Y a b k hx (closedImmersionDimension i.left hy)
end
end Q484.Local
