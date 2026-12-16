import Q484.Crystal.Transport
import Q484.Crystal.KahlerPrimitive

namespace Q484.Crystal
open Filter
variable {R K : Type*} [CommRing R] [NormedField K]

theorem trace_transport_product_map {D : Type*} [CommRing D] (ι : R →+* D)
    (B : ℕ → Matrix (Fin 2) (Fin 2) R) (F : ℕ → Matrix (Fin 2) (Fin 2) D)
    (hF : ∀ n, (B n).map ι = F n) (n : ℕ) :
    (frobeniusProduct B n).map ι = frobeniusProduct F n := by
  induction n with
  | zero => exact Matrix.map_one ι (map_zero ι) (map_one ι)
  | succ n ih => rw [frobeniusProduct,frobeniusProduct,Matrix.map_mul,ih,hF]

theorem trace_transport_reduction (ι : R →+* K) (hi : ∀ a, ‖ι a‖ ≤ 1)
    (π : R) (m : ℕ → ℕ) (A B : ℕ → Matrix (Fin 2) (Fin 2) R)
    (E F : ℕ → Matrix (Fin 2) (Fin 2) K)
    (hE : ∀ n, (A n).map ι = E n) (hF : ∀ n, (B n).map ι = F n)
    (red : ∀ᶠ n in atTop,
      (A n).map (Ideal.Quotient.mk (Ideal.span ({π ^ m n} : Set R))) =
      (frobeniusProduct B n).map (Ideal.Quotient.mk (Ideal.span ({π ^ m n} : Set R)))) :
    ∀ᶠ n in atTop, ∀ i j, ∃ a : K, ‖a‖ ≤ 1 ∧
      (E n - frobeniusProduct F n) i j = (ι π) ^ m n * a := by
  filter_upwards [red] with n hn
  intro i j
  have hm : A n i j - frobeniusProduct B n i j ∈ Ideal.span ({π ^ m n} : Set R) :=
    Ideal.Quotient.eq.mp (congrArg (fun M => M i j) hn)
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp hm
  refine ⟨ι a,hi a,?_⟩
  rw [← hE n,← trace_transport_product_map ι B F hF n,Matrix.sub_apply,
    Matrix.map_apply,Matrix.map_apply,← map_sub,ha,map_mul,map_pow]

theorem trace_transport_rows {D H : Type*} [CommRing D] [AddCommGroup H] [Module D H]
    (e : Fin 2 → H) (he : LinearIndependent D e)
    (A B : Matrix (Fin 2) (Fin 2) D)
    (h : ∀ i, ∑ j, A i j • e j = ∑ j, B i j • e j) : A = B := by
  apply Matrix.ext
  intro i j
  apply sub_eq_zero.mp
  refine Fintype.linearIndependent_iff.mp he (fun k => A i k - B i k) ?_ j
  simp only [sub_smul,Finset.sum_sub_distrib,h,sub_self]

universe u
theorem trace_transport_primitive_rows {D : Type*} [CommRing D] {B C T U V S : Type u}
    [CommRing B] [CommRing C] [CommRing T] [CommRing U] [CommRing V] [CommRing S]
    [Algebra D B] [Algebra D C] [Algebra D T] [Algebra D U] [Algebra D V] [Algebra D S]
    [Algebra B T] [Algebra C T] [IsScalarTower D B T] [IsScalarTower D C T]
    [Algebra U S] [Algebra V S] [IsScalarTower D U S] [IsScalarTower D V S]
    {L M J : Type*} (P : PrimitiveCover D B C T U V S L M J)
    (i k : L) (j l : M)
    (x : Fin 2 → (curveCech D B C T).homology)
    (e : Fin 2 → (curveCech D U V S).homology) (he : LinearIndependent D e)
    (A G : Matrix (Fin 2) (Fin 2) D)
    (ha : ∀ a, P.homologyMap i j (x a) = ∑ b, A a b • e b)
    (hg : ∀ a, P.homologyMap k l (x a) = ∑ b, G a b • e b) : A = G := by
  apply trace_transport_rows e he
  intro a
  rw [← ha,← hg,P.homology_independent i j k l]

end Q484.Crystal

