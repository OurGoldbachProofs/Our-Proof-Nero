import Q473Plus.Lie.PowerChart
namespace Q473Plus.Lie.Greenberg
open Polynomial
variable {A ι R S : Type*} [CommRing A] [CommRing R] [CommRing S] [Fintype ι]

def form (a : Option ι → Option ι → A) (f : A →+* R) (q : R) (y : ι → R) : R :=
  ∑ i, ∑ j, f (a i j) * i.elim q y * j.elim q y

theorem form_map (a : Option ι → Option ι → A) (f : A →+* R)
    (q : R) (y : ι → R) (h : R →+* S) :
    h (form a f q y) = form a (h.comp f) (h q) (fun i => h (y i)) := by
  have eq (i : Option ι) : h (i.elim q y) = i.elim (h q) (fun j => h (y j)) := by
    cases i <;> rfl
  simp only [form,map_sum,map_mul,eq,RingHom.comp_apply]

theorem form_scale (a : Option ι → Option ι → A) (f : A →+* R)
    (q : R) (y : ι → R) (δ : R) :
    form a f (δ*q) (fun i => δ*y i) = δ^2 * form a f q y := by
  have eq (i : Option ι) : i.elim (δ*q) (fun j => δ*y j) = δ * i.elim q y := by
    cases i <;> rfl
  simp only [form,Finset.mul_sum,eq]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem form_commute (a : Option ι → Option ι → A) (h : A →+* R)
    (q : A) (y : ι → A[X]) :
    (form a C (C q) y).map h = form a (C.comp h) (C (h q)) (fun i => (y i).map h) := by
  have e : (mapRingHom h).comp (C : A →+* A[X]) = C.comp h := by
    ext x
    simp
  have m := form_map a C (C q) y (mapRingHom h)
  rw [e] at m
  simpa using m

end Q473Plus.Lie.Greenberg
