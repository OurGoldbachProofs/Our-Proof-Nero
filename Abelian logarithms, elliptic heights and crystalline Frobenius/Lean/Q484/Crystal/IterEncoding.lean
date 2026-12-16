import Q484.Crystal.GraphEncoding

namespace Q484.Crystal
open MvPolynomial
noncomputable section
variable {B k : Type*} [CommRing B] [Field k]

private abbrev IterSlots (n : ℕ) := (Fin 3 ⊕ Fin (n+1)) × Bool

/- Reuse the three-edge graph certificate, repeating the second edge. -/
private def iterSlot (n : ℕ) : Bool × Fin 3 × Bool → IterSlots n
  | (false,j,i) => (.inl (if j = 0 then 0 else 1),i)
  | (true,j,i) => (.inl (if j = 0 then 1 else 2),i)

def iterEquations (W : WeierstrassCurve B) (P Q : Bool → MvPolynomial Bool B) (n : ℕ) :
    ((Bool × Fin 3 × Bool) ⊕ Fin (n+1)) → MvPolynomial (IterSlots n) B
  | .inl i => rename (iterSlot n) (graphEquations W P Q i)
  | .inr i => rename (fun j => (Sum.inr i,j)) (planeEquation W)

def iterDomain (Q : Bool → MvPolynomial Bool B) (n : ℕ) : MvPolynomial (IterSlots n) B :=
  rename (iterSlot n) (graphDenominator Q)

private theorem iter_rename {α β : Type*} (s : B →+* k) (z : β → k) (u : α → β)
    (p : MvPolynomial α B) :
    eval z (map s (rename u p)) = eval (z ∘ u) (map s p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p l hp => simp only [map_mul,hp,rename_X,map_X,eval_X,Function.comp_apply]

private theorem iter_aux (s : B →+* k) (W : WeierstrassCurve B)
    [(W.map s).toAffine.IsElliptic] (v : Bool → k) :
    eval v (map s (planeEquation W)) = 0 ↔
      ∃ a ∈ affineOpen (W.map s).toAffine, ∀ j, affineCoords (W.map s).toAffine a j = v j := by
  let E := (W.map s).toAffine
  have eq : eval v (map s (planeEquation W)) = 0 ↔ E.Equation (v false) (v true) := by
    rw [planeEquation_map, WeierstrassCurve.Affine.equation_iff]
    simp only [E, planeEquation, planeCleared, map_sub, map_add, map_mul, map_pow,
      eval_C, eval_X, one_pow, mul_one, sub_eq_zero]
  rw [eq]
  constructor
  · intro h
    exact ⟨.some _ _ (E.equation_iff_nonsingular.mp h),(fun he => by cases he),
      fun j => by cases j <;> rfl⟩
  · rintro ⟨a,ha,h⟩
    rw [← h false,← h true]
    cases a with
    | zero => exact (ha rfl).elim
    | some x y he => exact he.1

set_option maxHeartbeats 1500000 in
theorem iterEncoding_iff (s : B →+* k) (W : WeierstrassCurve B)
    [(W.map s).toAffine.IsElliptic] (P Q : Bool → MvPolynomial Bool B)
    (n : ℕ) (z : (Fin 3 ⊕ Fin (n+1)) × Bool → k) :
    ((∀ i, eval z (map s (iterEquations W P Q n i)) = 0) ∧
      eval z (map s (iterDomain Q n)) ≠ 0) ↔
    ∃ (x : Fin 3 → (W.map s).toAffine.Point) (a : Fin (n+1) → (W.map s).toAffine.Point),
      onGraph (W.map s).toAffine (map s ∘ P) (map s ∘ Q) (x 0) (x 1) ∧
      onGraph (W.map s).toAffine (map s ∘ P) (map s ∘ Q) (x 1) (x 2) ∧
      (∀ i, a i ∈ affineOpen (W.map s).toAffine) ∧
      (∀ i j, affineCoords (W.map s).toAffine (x i) j = z (.inl i,j)) ∧
      (∀ i j, affineCoords (W.map s).toAffine (a i) j = z (.inr i,j)) := by
  let E := (W.map s).toAffine
  rw [iterDomain,iter_rename]
  constructor
  · rintro ⟨eq,nz⟩
    obtain ⟨u,v,h⟩ := (graphEncoding_iff s W P Q (z ∘ iterSlot n)).mp
      ⟨fun i => (iter_rename s z (iterSlot n) _).symm.trans (eq (.inl i)),nz⟩
    have middle : v 0 = u 1 := by
      apply affineCoords_inj E (h 0).1.2.2.1 (h 1).1.1
      rw [(h 0).2.2,(h 1).2.1]
      rfl
    have aux (i : Fin (n+1)) :
        ∃ a ∈ affineOpen E, ∀ j, affineCoords E a j = z (.inr i,j) := by
      apply (iter_aux s W (fun j => z (.inr i,j))).mp
      exact (iter_rename s z (fun j => (Sum.inr i,j)) (planeEquation W)).symm.trans
        (eq (.inr i))
    choose a ha ca using aux
    refine ⟨![u 0,v 0,v 1],a,(h 0).1,?_,ha,?_,ca⟩
    · change onGraph E _ _ (v 0) (v 1)
      rw [middle]
      exact (h 1).1
    · intro i j
      fin_cases i
      · exact congrFun (h 0).2.1 j
      · exact congrFun (h 0).2.2 j
      · exact congrFun (h 1).2.2 j
  · rintro ⟨x,a,h0,h1,ha,cx,ca⟩
    have cert := (graphEncoding_iff s W P Q (z ∘ iterSlot n)).mpr
      ⟨fun i => x (if i = 0 then 0 else 1),fun i => x (if i = 0 then 1 else 2),
        fun i => ⟨(by by_cases hi : i = 0 <;> simp [hi,h0,h1]),
          funext (cx (if i = 0 then 0 else 1)), funext (cx (if i = 0 then 1 else 2))⟩⟩
    refine ⟨?_,cert.2⟩
    rintro (i|i)
    · rw [iterEquations,iter_rename]
      exact cert.1 i
    · rw [iterEquations,iter_rename]
      exact (iter_aux s W _).mpr ⟨a i,ha i,ca i⟩

end
end Q484.Crystal
