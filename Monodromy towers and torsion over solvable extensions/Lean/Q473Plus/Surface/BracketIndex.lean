import Q473Plus.Surface.Action

namespace Q473Plus.Surface
variable {R : Type*} [CommRing R]

def surfaceCoords (D v w : R) : (Fin 4 → R) →ₗ[R] (R × R × R) where
  toFun X := (v*X 2-w*X 0,v*X 1+D*w*X 3,w*X 1+v*X 3)
  map_add' := by intros; ext <;> simp <;> ring
  map_smul' := by intros; ext <;> simp <;> ring

theorem surfaceCoords_surj (D v w : R) (hu : IsUnit (v^2-D*w^2)) :
    Function.Surjective (surfaceCoords D v w) := by
  obtain ⟨e,he⟩ := isUnit_iff_exists_inv.mp hu
  rintro ⟨A,B,C⟩
  refine ⟨![D*w*e*A,e*(v*B-D*w*C),v*e*A,e*(v*C-w*B)],?_⟩
  ext <;> simp [surfaceCoords]
  · linear_combination A*he
  · linear_combination B*he
  · linear_combination C*he

set_option maxHeartbeats 650000 in
theorem surfaceP_iff (D t v w : R) (hu : IsUnit (v^2-D*w^2)) (X : Fin 4 → R) :
    X ∈ surfaceP D t v w ↔
      t^2 ∣ v*X 2-w*X 0 ∧ t^4 ∣ v*X 1+D*w*X 3 ∧ t^2 ∣ w*X 1+v*X 3 := by
  constructor
  · rintro ⟨k,Y,rfl,z,hz⟩
    refine ⟨⟨v*Y 2-w*Y 0,?_⟩,⟨z,?_⟩,⟨w*Y 1+v*Y 3,?_⟩⟩
    · simp; ring
    · simp; linear_combination t^2*hz
    · simp; ring
  rintro ⟨⟨A,hA⟩,⟨B,hB⟩,⟨C,hC⟩⟩
  obtain ⟨e,he⟩ := isUnit_iff_exists_inv.mp hu
  refine ⟨e*(v*X 0-D*w*X 2),
    ![e*D*w*A,e*(v*t^2*B-D*w*C),e*v*A,e*(v*C-w*t^2*B)],?_,?_⟩
  · funext i
    fin_cases i <;> simp
    · linear_combination -X 0*he + e*D*w*hA
    · linear_combination -X 1*he + e*v*hB - e*D*w*hC
    · linear_combination -X 2*he + e*v*hA
    · linear_combination -X 3*he + e*v*hC - e*w*hB
  · refine ⟨e*(v^2-D*w^2)*B,?_⟩
    simp; ring

theorem surfaceP_index (D t v w : R) (hu : IsUnit (v^2-D*w^2)) :
    Nat.card ((Fin 4 → R) ⧸ surfaceP D t v w) =
      Nat.card (R ⧸ Ideal.span ({t^2} : Set R)) *
        (Nat.card (R ⧸ Ideal.span ({t^4} : Set R)) *
         Nat.card (R ⧸ Ideal.span ({t^2} : Set R))) := by
  let I := Ideal.span ({t^2} : Set R)
  let J := Ideal.span ({t^4} : Set R)
  let g := (I.mkQ.prodMap (J.mkQ.prodMap I.mkQ)).comp (surfaceCoords D v w)
  have sur : Function.Surjective g := by
    rintro ⟨x,y,z⟩
    obtain ⟨A,rfl⟩ := I.mkQ_surjective x
    obtain ⟨B,rfl⟩ := J.mkQ_surjective y
    obtain ⟨C,rfl⟩ := I.mkQ_surjective z
    obtain ⟨X,hX⟩ := surfaceCoords_surj D v w hu (A,B,C)
    exact ⟨X, by simp [g,hX]⟩
  have ker : LinearMap.ker g = surfaceP D t v w := by
    ext X
    rw [surfaceP_iff D t v w hu X]
    change (Ideal.Quotient.mk I (v*X 2-w*X 0), Ideal.Quotient.mk J (v*X 1+D*w*X 3),
      Ideal.Quotient.mk I (w*X 1+v*X 3)) = (0,0,0) ↔ _
    simp only [Prod.mk.injEq,Ideal.Quotient.eq_zero_iff_mem,I,J,Ideal.mem_span_singleton]
  rw [← ker,← Nat.card_prod,← Nat.card_prod]
  exact Nat.card_congr (LinearMap.quotKerEquivOfSurjective g sur).toEquiv

end Q473Plus.Surface

