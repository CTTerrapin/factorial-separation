module

public import Mathlib.Data.Nat.Factorial.Basic
public meta import Lean.Elab.Term

@[expose] public section
namespace Separation.SquareCheck

/- Only the two final strict inequalities are trusted, by kernel reduction.
The Newton iteration can therefore use a fixed number of precision levels. -/
def bits : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, n =>
    let b := 1 <<< k
    let m := n >>> b
    if m == 0 then bits k n else b + bits k m
def approx : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | r+1, f, c =>
    if c == 0 then 1 else
    let k := (c-1)/2
    let a := approx r (f >>> (2*k+2)) (c/2)
    (a <<< k) + (f >>> (k+2))/a

def candidate (f : Nat) : Nat :=
  let a := approx 20 f (bits 20 f/2)
  if a*a > f then a-1 else a

def good (n f : Nat) : Bool :=
  let b := candidate f
  b*b + n*n < f && f + n*n < (b+1)*(b+1)

def sweep : Nat → Nat → Nat → Nat
  | 0, _, f => f
  | k+1, i, f =>
    if good i f then sweep k (i+1) ((i+1)*f) else 0

def Window (i j f g : ℕ) : Prop :=
  i.factorial = f → j.factorial = g ∧
  ∀ n m : ℕ, i ≤ n → n < j →
    m^2 + n*n < n.factorial ∨ n.factorial + n*n < m^2

lemma join {i j k f g h : ℕ} (l : Window i j f g) (r : Window j k g h) :
    Window i k f h := by
  intro hf
  obtain ⟨hg, hl⟩ := l hf
  obtain ⟨hh, hr⟩ := r hg
  refine ⟨hh, ?_⟩
  intro n m hi hk
  rcases lt_or_ge n j with hj | hj
  · exact hl n m hi hj
  · exact hr n m hj hk

lemma certify (i k f g : ℕ) (hc : sweep k i f = g) (hg : g ≠ 0) :
    Window i (i+k) f g := by
  induction k generalizing i f with
  | zero =>
    rw [sweep] at hc
    exact fun hf => ⟨hf.trans hc, fun n m lo hi => by omega⟩
  | succ k ih =>
    rw [sweep] at hc
    split at hc
    next h =>
      intro hf
      have hs : (i+1).factorial = (i+1)*f := by rw [Nat.factorial_succ, hf]
      obtain ⟨he, hr⟩ := ih _ _ hc hs
      rw [show i+(k+1)=i+1+k by omega]
      refine ⟨he, ?_⟩
      intro n m hi hn
      by_cases hni : n = i
      · subst n
        have ht : candidate f * candidate f + i*i < f ∧
            f + i*i < (candidate f+1)*(candidate f+1) := by
          simpa only [good, Bool.and_eq_true, decide_eq_true_eq] using h
        rw [hf, Nat.pow_two]
        rcases le_or_gt m (candidate f) with hle|hgt
        · exact .inl (lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul hle hle) _) ht.1)
        · exact .inr (lt_of_lt_of_le ht.2 (Nat.mul_le_mul hgt hgt))
      · exact hr n m (by omega) hn
    next => exact (hg hc.symm).elim

/- The meta code supplies candidate boundary values. Each boundary has to
be proved from the previous boundary by the kernel, starting with 8!. -/
open Lean Elab Term
meta def factInterval (lo : Nat) : Nat → Nat
  | 0 => 1
  | n+1 =>
    if n == 0 then lo else
    let left := (n+1)/2
    factInterval lo left * factInterval (lo+left) (n+1-left)
termination_by n => n
decreasing_by all_goals simp_all; omega

/- Split large numerals into balanced shifts and sums. This keeps the
decimal conversions in a standard Lean export small. The kernel reduces
this expression and checks every transition just as for a single numeral. -/
meta def chunked (x : Nat) : Nat → Expr
  | 0 => mkNatLit x
  | k+1 =>
    if x < 2^8192 then mkNatLit x else
    let b := (x.log2 + 1)/2
    let hi := chunked (x >>> b) k
    let lo := chunked (x % (2^b)) k
    mkApp2 (mkConst ``Nat.add) (mkApp2 (mkConst ``Nat.shiftLeft) hi (mkNatLit b)) lo

elab "factLit% " n:num : term => do
  return chunked (factInterval 1 n.getNat) 10

end Separation.SquareCheck
