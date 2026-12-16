import Q473Plus.Surface.AdelicTeich
import Q473Plus.Surface.AdelicComplete

namespace Q473Plus.Surface
open QuadraticAlgebra

variable {p q : ℕ} [Fact p.Prime]

theorem quadChoose (h : 5 ≤ p) :
    ∃ D : ℤ_[p], IsUnit D ∧ ¬ IsSquare (PadicInt.toZMod D) := by
  have hc : ringChar (ZMod p) ≠ 2 := by rw [ringChar.eq (ZMod p) p]; omega
  obtain ⟨a,ha⟩ := FiniteField.exists_nonsquare hc
  obtain ⟨D,rfl⟩ := ZMod.ringHom_surjective PadicInt.toZMod a
  refine ⟨D,?_,ha⟩
  by_contra hn
  have he : D ∈ IsLocalRing.maximalIdeal ℤ_[p] := hn
  rw [← PadicInt.ker_toZMod,RingHom.mem_ker] at he
  exact ha ⟨0,by rw [he,zero_mul]⟩

theorem quadEuler (h : 5 ≤ p) {a : ZMod p} (ha : ¬ IsSquare a) :
    a^(p/2) = -1 := by
  have nz : a ≠ 0 := fun e => ha ⟨0,by rw [e,zero_mul]⟩
  have odd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  obtain ⟨t,ht⟩ := odd
  have e : (a^(p/2))^2 = (1 : ZMod p)^2 := by
    rw [← pow_mul,show p/2*2 = p-1 by omega,ZMod.pow_card_sub_one_eq_one nz,one_pow]
  exact (eq_or_eq_neg_of_sq_eq_sq _ _ e).resolve_left (fun eq =>
    ha ((ZMod.euler_criterion p nz).mpr eq))

theorem quadFrob (h : 5 ≤ p) (D : ℤ_[p]) (hd : ¬ IsSquare (PadicInt.toZMod D))
    (x : quadOrder D) : quadReduce D (star x) = (quadReduce D x)^p := by
  let _ : Fact (¬ IsSquare (PadicInt.toZMod D)) := ⟨hd⟩
  let _ : CharP (quadResidue D) p :=
    charP_of_injective_ringHom (f := algebraMap (ZMod p) (quadResidue D))
      (algebraMap (ZMod p) (quadResidue D)).injective p
  let f := algebraMap (ZMod p) (quadResidue D)
  let w : quadResidue D := ⟨0,1⟩
  have ws : w^2 = f (PadicInt.toZMod D) := by
    ext <;> simp [w,f,sq]
  have hw : w^p = -w := by
    obtain ⟨n,hn⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    calc
      _ = (w^2)^(p/2) * w := by rw [← pow_mul,← pow_succ,show 2*(p/2)+1=p by omega]
      _ = -w := by rw [ws,← map_pow,quadEuler h hd,map_neg,map_one,neg_one_mul]
  have e : quadReduce D x = f (PadicInt.toZMod x.re) + f (PadicInt.toZMod x.im)*w := by
    ext <;> simp [quadReduce,f,w]
  rw [e,add_pow_char,mul_pow,hw,← map_pow f,← map_pow f,ZMod.pow_card,ZMod.pow_card]
  ext <;> simp [quadReduce,f,w]

theorem quadLift (hq : 2 ≤ q) (hp : selectedPrime q p) (D : ℤ_[p])
    (hd : ¬ IsSquare (PadicInt.toZMod D)) :
    ∃ x : quadOrder D, x.norm = 1 ∧ orderOf x = 2^q-1 ∧
      orderOf (quadReduce D x) = 2^q-1 ∧ x^(p+1) = 1 := by
  let _ : Fact (¬ IsSquare (PadicInt.toZMod D)) := ⟨hd⟩
  let _ : CharP (quadResidue D) p :=
    charP_of_injective_ringHom (f := algebraMap (ZMod p) (quadResidue D))
      (algebraMap (ZMod p) (quadResidue D)).injective p
  let _ : Finite (quadResidue D) := Finite.of_equiv _ (equivProd (PadicInt.toZMod D) 0).symm
  let _ := quadComplete D
  have card : Nat.card (quadResidue D) = p^2 := by
    rw [Nat.card_congr (equivProd (PadicInt.toZMod D) 0),Nat.card_prod,
      Nat.card_eq_fintype_card,ZMod.card,sq]
  obtain ⟨u,hu,hn⟩ := selected_root hp card
  obtain ⟨x,e,n,o,b⟩ := norm_one_lift (quadReduce D) (quadSurj D) (quadFrob hp.1 D hd)
    hq hu hn
  refine ⟨x,?_,o,by rw [e,hu],b⟩
  exact norm_eq_one_iff_mem_unitary.mpr (Unitary.mem_iff_self_mul_star.mpr n)

end Q473Plus.Surface

