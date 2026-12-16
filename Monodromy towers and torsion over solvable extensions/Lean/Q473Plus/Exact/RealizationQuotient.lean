import Q473Plus.Exact.RealizationAnnihilator

namespace Q473Plus.Exact.Words

variable {p n : ℕ} [Fact p.Prime] {A G : Type*} [AddCommGroup A] [Group G]

def quotientKernel (first last middle : Fin n)
    (e : A ≃+ Module.Dual (ZMod p) ((Fin n → ZMod p) × (Fin n → ZMod p))) :
    AddSubgroup A :=
  (killPlane (ZMod p) first last middle).toAddSubgroup.comap e.toAddMonoidHom

theorem quotientKernel_stable [MulAction G A] (first last middle : Fin n)
    (e : A ≃+ Module.Dual (ZMod p) ((Fin n → ZMod p) × (Fin n → ZMod p)))
    (act : G → ((Fin n → ZMod p) × (Fin n → ZMod p)) → ((Fin n → ZMod p) × (Fin n → ZMod p)))
    (pair : ∀ (g : G) x y, e (g • x) y = e x (act g⁻¹ y))
    (triv : ∀ g y, act g y = y) (g : G) (x : A) (hx : x ∈ quotientKernel first last middle e) :
    g • x ∈ quotientKernel first last middle e := by
  have eq : g • x = x := by
    apply e.injective
    apply LinearMap.ext
    intro y
    rw [pair,triv]
  rwa [eq]

theorem quotientKernel_dual (first last middle : Fin n) (hm : middle ≠ last)
    (e : A ≃+ Module.Dual (ZMod p) ((Fin n → ZMod p) × (Fin n → ZMod p)))
    (v : (Fin n → ℤ_[p]) × (Fin n → ℤ_[p])) :
    (∀ x ∈ quotientKernel first last middle e, e x (residueReduction p n v) = 0) ↔
    v ∈ (planeMap first last middle).range.comap (residueReduction p n) := by
  refine Iff.trans ?_ (plane_double_annihilator first last middle hm (residueReduction p n v))
  constructor
  · intro h f hf
    obtain ⟨x,rfl⟩ := e.surjective f
    exact h x hf
  · exact fun h x hx => h (e x) hx

theorem away_injective {ℓ m : ℕ} [Fact ℓ.Prime] (hne : p ≠ ℓ)
    {B : Type*} [AddCommGroup B] (f : A →+ B) (dual : B →+ A)
    (comp : ∀ a, dual (f a) = p • a) (tors : ∀ a : A, ℓ^m • a = 0) :
    Function.Injective f := by
  intro a b hab
  have h : p • (a-b) = 0 := by rw [← comp,map_sub,hab,sub_self,map_zero]
  have cop := (Nat.coprime_primes (Fact.out : p.Prime) (Fact.out : ℓ.Prime)).mpr hne
  have hcop := cop.pow_right m
  have bez := Nat.gcd_eq_gcd_ab p (ℓ^m)
  rw [show p.gcd (ℓ^m) = 1 from hcop,Nat.cast_one] at bez
  apply sub_eq_zero.mp
  calc
    a-b = (1 : ℤ) • (a-b) := (one_smul _ _).symm
    _ = 0 := by
      rw [bez,add_smul,mul_comm (p : ℤ),mul_smul,mul_comm ((ℓ^m : ℕ) : ℤ),mul_smul,
        natCast_zsmul,natCast_zsmul,h,tors,smul_zero,smul_zero,add_zero]

theorem away_quotient_fixed_zero {ℓ m : ℕ} [Fact ℓ.Prime] (hne : p ≠ ℓ)
    {B : Type*} [AddCommGroup B] [MulAction G A] [MulAction G B]
    (f : A →+ B) (dual : B →+ A) (comp : ∀ b, f (dual b) = p • b)
    (tors : ∀ b : B, ℓ^m • b = 0) (equiv : ∀ (g : G) b, dual (g • b) = g • dual b)
    (H : Subgroup G) (zero : ∀ a : A, (∀ g ∈ H, g • a = a) → a = 0)
    (b : B) (fixed : ∀ g ∈ H, g • b = b) : b = 0 := by
  apply away_injective hne dual f comp tors
  rw [map_zero]
  exact zero _ (fun g hg => by rw [← equiv,fixed g hg])

end Q473Plus.Exact.Words
