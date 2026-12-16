import Q473Plus.Lie.Expression
namespace Q473Plus.Lie.Greenberg

structure RawOps (C : Type) where
  zero : C
  nat : ℕ → C
  add : C → C → C
  mul : C → C → C
  eqB : C → C → Bool

namespace RawOps
variable {C A : Type} [CommRing A] [DecidableEq A]
variable (o : RawOps C)

structure Models (e : C → A) : Prop where
  onto : Function.Surjective e
  zero : e o.zero = 0
  nat : ∀ n, e (o.nat n) = n
  add : ∀ a b, e (o.add a b) = e a + e b
  mul : ∀ a b, e (o.mul a b) = e a * e b
  eqB : ∀ a b, o.eqB a b = true ↔ e a = e b

def run (F : List C) : Expression C → C
  | .zero => o.zero
  | .entry a => if F.any (o.eqB a) then a else o.zero
  | .plus u v => o.add (run F u) (run F v)
  | .scale a u => o.mul a (run F u)

def expr (e : C → A) : Expression C → Expression A
  | .zero => .zero
  | .entry a => .entry (e a)
  | .plus u v => .plus (expr e u) (expr e v)
  | .scale a u => .scale (e a) (expr e u)

theorem expr_onto {e : C → A} (he : Function.Surjective e) :
    Function.Surjective (expr e) := by
  intro v
  induction v with
  | zero => exact ⟨.zero,rfl⟩
  | entry a =>
    obtain ⟨x,rfl⟩ := he a
    exact ⟨.entry x,rfl⟩
  | plus u v hu hv =>
    obtain ⟨x,rfl⟩ := hu
    obtain ⟨y,rfl⟩ := hv
    exact ⟨.plus x y,rfl⟩
  | scale a u hu =>
    obtain ⟨x,rfl⟩ := he a
    obtain ⟨y,rfl⟩ := hu
    exact ⟨.scale x y,rfl⟩

def inputs (e : C → A) (F : List C) : Finset A := (F.map e).toFinset

theorem inputs_cons (e : C → A) (x : C) (F : List C) :
    inputs e (x :: F) = insert (e x) (inputs e F) := by simp [inputs]

theorem run_spec {e : C → A} (h : o.Models e) (F : List C) (u : Expression C) :
    e (o.run F u) = (expr e u).value (inputs e F) := by
  induction u with
  | zero => exact h.zero
  | entry a =>
    have mem : F.any (o.eqB a) = true ↔ e a ∈ inputs e F := by
      simp only [inputs,List.any_eq_true,h.eqB,List.mem_toFinset,List.mem_map]
      exact exists_congr fun x => and_congr_right fun _ => eq_comm
    simp only [run,expr,Expression.value,mem,apply_ite e,h.zero]
  | plus u v hu hv => rw [run,h.add,hu,hv,expr,Expression.value]
  | scale a u hu => rw [run,h.mul,hu,expr,Expression.value]

end RawOps
end Q473Plus.Lie.Greenberg

