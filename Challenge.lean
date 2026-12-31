module

public import Init

@[expose] public section

namespace WindowBits
/-- Path of prefix counts. -/
abbrev Path := Nat → Int

/-- A binary path of length n. -/
def Binary (n : Nat) (p : Path) : Prop :=
  p 0 = 0 ∧ ∀ i, i < n → (p (i+1) = p i ∨ p (i+1) = p i + 1)

/-- Suffix counts. -/
def back (n : Nat) (p : Path) (i : Nat) : Int := p n - p (n-i)

/-- Identical unordered pairs of end counts at every depth. -/
def Deck (n : Nat) (p q : Path) : Prop :=
  ∀ i, i ≤ n →
    (p i = q i ∧ back n p i = back n q i) ∨
    (p i = back n q i ∧ back n p i = q i)

/-- Agreement up to reversal. -/
def Alike (n : Nat) (p q : Path) : Prop :=
  (∀ i, i ≤ n → p i = q i) ∨ (∀ i, i ≤ n → p i = back n q i)

/-- Parity toggles for a step of two. -/
def Good (f : Int → Int) : Prop := ∀ t : Int, 0 ≤ t → f t % 2 ≠ f (t+2) % 2

/-- Inclusive finite sum. -/
def sumTo (g : Nat → Int) : Nat → Int
  | 0 => g 0
  | k+1 => sumTo g k + g (k+1)

/-- Weight of a window. -/
def win (n : Nat) (p : Path) (i j : Nat) : Int := p n - p i - back n p j

/-- Sum of test values. -/
def score (f : Int → Int) (n : Nat) (p : Path) (k : Nat) : Int :=
  sumTo (fun i => f (win n p i (k-i))) k

/-- Window parity. -/
def bit (f : Int → Int) (n : Nat) (p : Path) (k : Nat) : Int :=
  score f n p k % 2

/-- Universal separation. -/
def Universal (f : Int → Int) : Prop :=
  ∀ (n : Nat) (p q : Path), Binary n p → Binary n q → Deck n p q →
    (∀ k, k < n → bit f n p k = bit f n q k) → Alike n p q

/-- Beginning of an asymmetric interval. -/
def Start (n : Nat) (p : Path) (i : Nat) : Prop :=
  0 < i ∧ 2*i ≤ n ∧ p (i-1) = back n p (i-1) ∧ p i ≠ back n p i

/-- First such beginning. -/
def Anchor (n : Nat) (p : Path) (a : Nat) : Prop :=
  Start n p a ∧ ∀ i, i < a → p i = back n p i

/-- Pair of beginnings used to choose a window length. -/
def Probe (n : Nat) (p : Path) (a b : Nat) : Prop :=
  Anchor n p a ∧ a < b ∧ Start n p b

/-- Exchange the end counts in the middle interval. -/
def flip (n b : Nat) (p : Path) (i : Nat) : Int :=
  if b ≤ i ∧ i+b ≤ n then back n p i else p i

instance (n : Nat) (p : Path) (i : Nat) : Decidable (Start n p i) := by
  unfold Start
  infer_instance

instance (n : Nat) (p : Path) (a : Nat) : Decidable (Anchor n p a) := by
  unfold Anchor
  infer_instance

instance (n : Nat) (p : Path) (a b : Nat) : Decidable (Probe n p a b) := by
  unfold Probe
  infer_instance

/-- Selected offsets. -/
def selected (n : Nat) (p : Path) : List Nat :=
  (List.range n).filter fun k =>
    (List.range n).any (fun a => decide (Probe n p a (k-a)))

/-- Smaller end counts. -/
def lower (n : Nat) (p : Path) : Path := fun i => min (p i) (back n p i)

/-- Probe for the indicated depth. -/
def query (n : Nat) (base : Path) (b : Nat) : Option Nat :=
  (List.range n).find? fun a => decide (Probe n base a b)

/-- Iterated reconstruction. -/
def build (f : Int → Int) (n : Nat) (base : Path) (target : Nat → Int) : Nat → Path
  | 0 => base
  | t+1 =>
    let q := build f n base target t
    match query n base (t+1) with
    | none => q
    | some a =>
      if bit f n q (a+(t+1)) = target (a+(t+1)) % 2 then q else flip n (t+1) q

/-- Decoder using the selected bits. -/
def decode (f : Int → Int) (n : Nat) (low : Path) (target : Nat → Int) : Path :=
  build f n low target n

/-- Prefix counts of a binary word. -/
def counts (x : Nat → Bool) : Path
  | 0 => 0
  | i+1 => counts x i + (x i).toInt

variable {n a b i j k : Nat} {p q z : Path} {f : Int → Int}
/-- Characterization of universal tests. -/
theorem classification (f : Int → Int) : Universal f ↔ Good f := by
  sorry

/-- Binary word recovery up to reversal. -/
theorem word_recovery {n : Nat} {x y : Nat → Bool} {f : Int → Int}
    (hf : Good f) (d : Deck n (counts x) (counts y))
    (h : ∀ k ∈ selected n (counts x), bit f n (counts x) k = bit f n (counts y) k) :
    (∀ i, i < n → x i = y i) ∨ (∀ i, i < n → x i = y (n-1-i)) := by
  sorry

/-- Lower bound for any separating label. -/
theorem minimum_bits (hp : Binary n p) (label : Path → Nat) (B : Nat)
    (bounded : ∀ q, Binary n q → Deck n p q → label q < 2 ^ B)
    (separates : ∀ q z, Binary n q → Binary n z → Deck n p q → Deck n p z →
      label q = label z → Alike n q z) :
    (selected n p).length ≤ B := by
  sorry

/-- The decoder recovers the path up to reversal. -/
theorem decode_correct (hf : Good f) (hp : Binary n p) (target : Nat → Int)
    (ht : ∀ k ∈ selected n p, target k % 2 = bit f n p k) :
    Binary n (decode f n (lower n p) target) ∧ Alike n p (decode f n (lower n p) target) := by
  sorry

end WindowBits
