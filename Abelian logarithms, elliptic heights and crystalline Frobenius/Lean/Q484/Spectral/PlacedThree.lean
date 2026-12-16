import Q484.Spectral.PlacedProduct
import Q484.Spectral.CorrectionWireCost

namespace Q484.Spectral
open scoped Classical
noncomputable section

variable {S C K : Type} [Fintype S] [Fintype C] [Fintype K]

def OrdinarySystem.placedMatrix (G : OrdinarySystem S) (a b : S) (X : Matrix C C ℂ) : ℝ :=
  G.placed (fun i : Bool => if i then b else a) (fun _ => C)
    (fun y => X (y false) (y true))

private def threeBasis (C K : Type) (p : Bool × Bool → S) : Option Bool → S → Type
  | none => incidenceBasis (fun i : Bool => if i then p (false,true) else p (false,false))
      (fun _ => C)
  | some true => incidenceBasis (fun i : Bool => if i then p (true,false) else p (false,true))
      (fun _ => K)
  | some false => incidenceBasis (fun i : Bool => if i then p (true,true) else p (true,false))
      (fun _ => C)

private instance threeFinite (p : Bool × Bool → S) :
    ∀ j s, Fintype (threeBasis C K p j s)
  | none, s => by unfold threeBasis; infer_instance
  | some true, s => by unfold threeBasis; infer_instance
  | some false, s => by unfold threeBasis; infer_instance

private def threeFactors (p : Bool × Bool → S) (X : Matrix C C ℂ)
    (Y : Matrix K K ℂ) (Z : Matrix C C ℂ) :
    ∀ j, (∀ s, threeBasis C K p j s) → ℂ
  | none => incidenceTensor (fun i : Bool => if i then p (false,true) else p (false,false))
      (fun _ => C) (fun y => X (y false) (y true))
  | some true => incidenceTensor (fun i : Bool => if i then p (true,false) else p (false,true))
      (fun _ => K) (fun y => Y (y false) (y true))
  | some false => incidenceTensor (fun i : Bool => if i then p (true,true) else p (true,false))
      (fun _ => C) (fun y => Z (y false) (y true))

private def threeRead (p : Bool × Bool → S) (s : S)
    (x : incidenceBasis p (correctionSource C K) s) :
    ∀ j, threeBasis C K p j s
  | none => fun i => match i with
    | ⟨false,h⟩ => x ⟨(false,false), h⟩
    | ⟨true,h⟩ => (x ⟨(false,true), h⟩).1
  | some true => fun i => match i with
    | ⟨false,h⟩ => (x ⟨(false,true), h⟩).2
    | ⟨true,h⟩ => (x ⟨(true,false), h⟩).1
  | some false => fun i => match i with
    | ⟨false,h⟩ => (x ⟨(true,false), h⟩).2
    | ⟨true,h⟩ => x ⟨(true,true), h⟩

private def threePack (p : Bool × Bool → S) (s : S)
    (x : ∀ j, threeBasis C K p j s) :
    incidenceBasis p (correctionSource C K) s
  | ⟨(false,false), h⟩ => x none ⟨false,h⟩
  | ⟨(false,true), h⟩ => (x none ⟨true,h⟩, x (some true) ⟨false,h⟩)
  | ⟨(true,false), h⟩ => (x (some true) ⟨true,h⟩, x (some false) ⟨false,h⟩)
  | ⟨(true,true), h⟩ => x (some false) ⟨true,h⟩

private theorem threeValue (G : OrdinarySystem S) (D : S → Type)
    (f g : ∀ s, Fintype (D s)) (T : (∀ s, D s) → ℂ) :
    @OrdinarySystem.value S _ G D f T = @OrdinarySystem.value S _ G D g T := by
  rw [Subsingleton.elim f g]

theorem OrdinarySystem.placedThree (G : OrdinarySystem S) (p : Bool × Bool → S)
    (X : Matrix C C ℂ) (Y : Matrix K K ℂ) (Z : Matrix C C ℂ) :
    G.placed p (correctionSource C K) (threeEdgeProduct X Y Z) =
      G.placedMatrix (p (false,false)) (p (false,true)) X *
      G.placedMatrix (p (false,true)) (p (true,false)) Y *
      G.placedMatrix (p (true,false)) (p (true,true)) Z := by
  have eq := G.mult (Option Bool) (threeBasis C K p) (threeFactors p X Y Z)
  rw [Fintype.prod_option, Fintype.prod_bool, ← mul_assoc] at eq
  refine Eq.trans ?_ (eq.trans (by
    unfold placedMatrix placed
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_ <;>
      exact threeValue G _ _ _ _))
  let f : ∀ s, incidenceBasis p (correctionSource C K) s ≃
      (∀ j, threeBasis C K p j s) := fun s =>
    { toFun := threeRead p s
      invFun := threePack p s
      left_inv := by
        intro x
        funext i
        rcases i with ⟨⟨_|_, _|_⟩, h⟩ <;> rfl
      right_inv := by
        intro x
        funext j
        rcases j with _ | (_|_) <;> funext i <;> rcases i with ⟨_|_,h⟩ <;> rfl }
  refine Eq.trans ?_ (G.relabel (D := incidenceBasis p (correctionSource C K))
    (E := fun s => ∀ j, threeBasis C K p j s) f (siteProduct (threeFactors p X Y Z)))
  unfold placed
  congr 1 <;> try exact Subsingleton.elim _ _
  funext x
  unfold siteProduct
  rw [Fintype.prod_option, Fintype.prod_bool, ← mul_assoc]
  rfl

end
end Q484.Spectral
