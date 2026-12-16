import Q484.Crystal.KahlerSmooth
import Q484.Crystal.TraceTransportInfinitySmooth

namespace Q484.Crystal
variable {S L M : Type*} [CommRing S]

theorem trace_transport_overlap_bezout (W : WeierstrassCurve.Affine S) [W.IsElliptic]
    (x y : L ⊕ M → S) (a b : L → S) (base : ∀ i, W.Equation (x i) (y i))
    (left : ∀ i, a i*(W.a₁*y (.inl i)-(3*(x (.inl i))^2+2*W.a₂*x (.inl i)+W.a₄))+
      b i*(2*y (.inl i)+W.a₁*x (.inl i)+W.a₃) = 1) :
    ∃ A B : L ⊕ M → S,
      (∀ i, A i*(W.a₁*y i-(3*(x i)^2+2*W.a₂*x i+W.a₄))+B i*(2*y i+W.a₁*x i+W.a₃) = 1) ∧
      ∀ i, A (.inl i) = a i ∧ B (.inl i) = b i := by
  have right (j : M) : ∃ c d : S,
      c*(W.a₁*y (.inr j)-(3*(x (.inr j))^2+2*W.a₂*x (.inr j)+W.a₄))+
      d*(2*y (.inr j)+W.a₁*x (.inr j)+W.a₃) = 1 :=
    smooth_partials_coprime W (base (.inr j))
  choose c d h using right
  refine ⟨Sum.elim a c,Sum.elim b d,?_,fun _ => ⟨rfl,rfl⟩⟩
  rintro (i|j)
  · exact left i
  · exact h j

theorem trace_transport_overlap_inf_bezout (W : WeierstrassCurve.Affine S) [W.IsElliptic]
    (x z : L ⊕ M → S) (a b : M → S) (base : ∀ i, pdInfinityEq W (x i) (z i) = 0)
    (right : ∀ j, a j * pdInfinityFx W (x (.inr j)) (z (.inr j)) +
      b j * pdInfinityFz W (x (.inr j)) (z (.inr j)) = 1) :
    ∃ A B : L ⊕ M → S,
      (∀ i, A i * pdInfinityFx W (x i) (z i) + B i * pdInfinityFz W (x i) (z i) = 1) ∧
      ∀ j, A (.inr j) = a j ∧ B (.inr j) = b j := by
  have left (i : L) : ∃ c d : S,
      c * pdInfinityFx W (x (.inl i)) (z (.inl i)) +
      d * pdInfinityFz W (x (.inl i)) (z (.inl i)) = 1 :=
    trace_transport_inf_smooth W _ _ (base (.inl i))
  choose c d h using left
  refine ⟨Sum.elim c a,Sum.elim d b,?_,fun _ => ⟨rfl,rfl⟩⟩
  rintro (i|j)
  · exact h i
  · exact right j

end Q484.Crystal
