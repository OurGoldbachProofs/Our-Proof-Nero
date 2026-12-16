import Q484.Upper.PolyAssemblyJoint


namespace Q484.Upper
open Q484.Local NumberField MvPolynomial

theorem polyFamilyJoint {P Ξ R Y D A F V : Type} [Fintype R] [DecidableEq A]
    [Fintype Y] [DecidableEq Y] [Field F] [NumberField F] [Fintype V]
    (left : Ξ → Bool) (key : Y → A) (row : Y → R → D)
    (U : P → Ξ × R → Matrix D D (MvPolynomial V F)) (mask : Ξ → Matrix Y Y F)
    (n : ℕ) {degree : ℕ} {H : ℝ}
    (hd : ∀ v l, left l = true → ∀ r i j, (U v (l,r) i j).totalDegree ≤ degree)
    (hA : jointEnvelope (fun z =>
      (∃ v l, left l = true ∧ ∃ r i j e, (U v (l,r) i j).coeff e = z) ∨
      (∃ l, left l = false ∧ ∃ i j, mask l i j = z)) H) :
    jointEnvelope (fun z => ∃ v : P, ∃ L : List Ξ, L.length ≤ n ∧
      ∃ i j e, ((L.map (polyAssembly left key row (U v) mask)).prod i j).coeff e = z)
      (n * ((max 1 (Fintype.card R) : ℕ) *
        (H + Real.log (((degree : ℝ)+1)^Fintype.card V)) +
        Real.log (max 1 (Fintype.card Y : ℝ) *
          (((Fintype.card R * degree : ℕ) : ℝ)+1)^Fintype.card V))) := by
  classical
  let letter : P × Ξ → Matrix Y Y (MvPolynomial V F) :=
    polyAssembly (fun x : P × Ξ => left x.2) key row
      (fun x => U x.1.1 (x.1.2,x.2)) (fun x => mask x.2)
  have h := polyAssemblyJoint (fun x : P × Ξ => left x.2) key row
    (fun x => U x.1.1 (x.1.2,x.2)) (fun x => mask x.2) n
    (degree := degree) (H := H) (fun x => hd x.1 x.2) (by
      obtain ⟨f,a,hf,ha,hfin,harch,hcost⟩ := hA
      refine ⟨f,a,hf,ha,?_,?_,hcost⟩
      · rintro w z (⟨x,hx,r,i,j,e,he⟩ | ⟨x,hx,i,j,he⟩)
        · exact hfin w z (Or.inl ⟨x.1,x.2,hx,r,i,j,e,he⟩)
        · exact hfin w z (Or.inr ⟨x.2,hx,i,j,he⟩)
      · rintro w z (⟨x,hx,r,i,j,e,he⟩ | ⟨x,hx,i,j,he⟩)
        · exact harch w z (Or.inl ⟨x.1,x.2,hx,r,i,j,e,he⟩)
        · exact harch w z (Or.inr ⟨x.2,hx,i,j,he⟩))
  have hmap (v : P) (L : List Ξ) :
      (L.map (Prod.mk v)).map letter = L.map (polyAssembly left key row (U v) mask) := by
    rw [List.map_map]
    rfl
  obtain ⟨f,a,hf,ha,hfin,harch,hcost⟩ := h
  refine ⟨f,a,hf,ha,?_,?_,hcost⟩
  · rintro w z ⟨v,L,hL,i,j,e,he⟩
    refine hfin w z ⟨L.map (Prod.mk v), by simpa using hL, i,j,e,?_⟩
    change (((L.map (Prod.mk v)).map letter).prod i j).coeff e = z
    rw [hmap]
    exact he
  · rintro w z ⟨v,L,hL,i,j,e,he⟩
    refine harch w z ⟨L.map (Prod.mk v), by simpa using hL, i,j,e,?_⟩
    change (((L.map (Prod.mk v)).map letter).prod i j).coeff e = z
    rw [hmap]
    exact he

end Q484.Upper

