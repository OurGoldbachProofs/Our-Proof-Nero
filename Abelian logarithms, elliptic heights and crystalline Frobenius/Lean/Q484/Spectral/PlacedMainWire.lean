import Q484.Spectral.PlacedMain
import Q484.Spectral.SystemIncidence
import Q484.Spectral.IncidentProduct

namespace Q484.Spectral
noncomputable section
open scoped Classical

variable {S : Type}

private theorem mainSumWire {C : Type} [Fintype C] (l r : C) :
    (∑ a : C, if l = a ∧ r = a then (1 : ℂ) else 0) = wireEnd l r := by
  rw [Finset.sum_eq_single r]
  · simp [wireEnd]
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

def splitHorizontal (p : Bool × Bool → S) (C : Type) (s : S) :
    incidenceBasis p (mainSource C Unit) s ≃
      incidenceBasis (fun b => p (b, b)) (fun _ => C) s where
  toFun x
    | ⟨false,h⟩ => x ⟨(false,false),h⟩
    | ⟨true,h⟩ => x ⟨(true,true),h⟩
  invFun y
    | ⟨(false,false),h⟩ => y ⟨false,h⟩
    | ⟨(false,true),h⟩ => ()
    | ⟨(true,false),h⟩ => ()
    | ⟨(true,true),h⟩ => y ⟨true,h⟩
  left_inv x := by
    funext i
    rcases i with ⟨⟨a,b⟩,h⟩
    cases a <;> cases b <;> rfl
  right_inv y := by
    funext i
    rcases i with ⟨(_ | _),h⟩ <;> rfl

theorem mainHorizontal_wire (C : Type) [Fintype C] (x : ∀ i, mainSource C Unit i) :
    mainHorizontal x = wireEnd (x (false,false)) (x (true,true)) := by
  have h (a : C) : x = mainBasis a () ↔ x (false,false) = a ∧ x (true,true) = a := by
    constructor
    · rintro rfl
      exact ⟨rfl,rfl⟩
    · rintro ⟨hl,hr⟩
      funext i
      rcases i with ⟨(_ | _),(_ | _)⟩
      · exact hl
      · rfl
      · rfl
      · exact hr
  unfold mainHorizontal
  simp only [h]
  exact mainSumWire (C := C) (x (false,false)) (x (true,true))

theorem placedMainHorizontal [Fintype S] (G : OrdinarySystem S) (p : Bool × Bool → S)
    (C : Type) [Fintype C] :
    G.placed p (mainSource C Unit) mainHorizontal =
      G.placed (fun b => p (b, b)) (fun _ => C) (fun y => wireEnd (y false) (y true)) := by
  unfold OrdinarySystem.placed
  have he := G.relabel (D := incidenceBasis p (mainSource C Unit))
    (E := incidenceBasis (fun b => p (b, b)) (fun _ => C)) (splitHorizontal p C)
    (incidenceTensor (fun b => p (b, b)) (fun _ => C) (fun y => wireEnd (y false) (y true)))
  refine Eq.trans ?_ (he.trans (mainValueCongr G _ _ _ _ _ rfl))
  refine mainValueCongr G _ _ _ _ _ ?_
  funext x
  exact mainHorizontal_wire C ((incidenceEquiv p (mainSource C Unit)).symm x)

def splitInclined (p : Bool × Bool → S) (C : Type) (s : S) :
    incidenceBasis p (mainSource Unit C) s ≃
      incidenceBasis (fun b => p (b, !b)) (fun _ => C) s where
  toFun x
    | ⟨false,h⟩ => x ⟨(false,true),h⟩
    | ⟨true,h⟩ => x ⟨(true,false),h⟩
  invFun y
    | ⟨(false,false),h⟩ => ()
    | ⟨(false,true),h⟩ => y ⟨false,h⟩
    | ⟨(true,false),h⟩ => y ⟨true,h⟩
    | ⟨(true,true),h⟩ => ()
  left_inv x := by
    funext i
    rcases i with ⟨⟨a,b⟩,h⟩
    cases a <;> cases b <;> rfl
  right_inv y := by
    funext i
    rcases i with ⟨(_ | _),h⟩ <;> rfl

theorem mainInclined_wire (C : Type) [Fintype C] (x : ∀ i, mainSource Unit C i) :
    mainInclined x = wireEnd (x (false,true)) (x (true,false)) := by
  have h (a : C) : x = mainBasis () a ↔ x (false,true) = a ∧ x (true,false) = a := by
    constructor
    · rintro rfl
      exact ⟨rfl,rfl⟩
    · rintro ⟨hl,hr⟩
      funext i
      rcases i with ⟨(_ | _),(_ | _)⟩
      · rfl
      · exact hl
      · exact hr
      · rfl
  unfold mainInclined
  simp only [h]
  exact mainSumWire (C := C) (x (false,true)) (x (true,false))

theorem placedMainInclined [Fintype S] (G : OrdinarySystem S) (p : Bool × Bool → S)
    (C : Type) [Fintype C] :
    G.placed p (mainSource Unit C) mainInclined =
      G.placed (fun b => p (b, !b)) (fun _ => C) (fun y => wireEnd (y false) (y true)) := by
  unfold OrdinarySystem.placed
  have he := G.relabel (D := incidenceBasis p (mainSource Unit C))
    (E := incidenceBasis (fun b => p (b, !b)) (fun _ => C)) (splitInclined p C)
    (incidenceTensor (fun b => p (b, !b)) (fun _ => C) (fun y => wireEnd (y false) (y true)))
  refine Eq.trans ?_ (he.trans (mainValueCongr G _ _ _ _ _ rfl))
  refine mainValueCongr G _ _ _ _ _ ?_
  funext x
  exact mainInclined_wire C ((incidenceEquiv p (mainSource Unit C)).symm x)

end
end Q484.Spectral
