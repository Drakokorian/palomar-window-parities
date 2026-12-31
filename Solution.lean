module

public import Init

@[expose] public section

section
/-!
# Optimal window parities for reconstruction from unordered end counts

An n-letter binary word is represented by its cumulative counts at positions
0 through n. All observations and conclusions ignore values outside this interval.
Only Lean's standard initial library is used.

Main results
* classification and four_rules determine exactly which Boolean tests work.
* recover and word_recovery use only the selected deletion counts.
* build_spec and decode_correct certify the executable decoder.
* fixed_deck and attain give bijectivity up to reversal.
* label_bound and minimum_bits prove optimality for every fixed deck.

At deletion count k, the contiguous windows have length n-k. The mathematical
model includes all n, including zero, and imposes no restrictions on codewords.
The classical counting argument for the lower bound is separate from the decoder.
-/

namespace WindowBits

abbrev Path := Nat → Int

def Binary (n : Nat) (p : Path) : Prop :=
  p 0 = 0 ∧ ∀ i, i < n → (p (i+1) = p i ∨ p (i+1) = p i + 1)

def back (n : Nat) (p : Path) (i : Nat) : Int := p n - p (n-i)

def Deck (n : Nat) (p q : Path) : Prop :=
  ∀ i, i ≤ n →
    (p i = q i ∧ back n p i = back n q i) ∨
    (p i = back n q i ∧ back n p i = q i)

def Alike (n : Nat) (p q : Path) : Prop :=
  (∀ i, i ≤ n → p i = q i) ∨ (∀ i, i ≤ n → p i = back n q i)

/-- The statistic takes an integer-valued test. Only its low bit is observed. -/
def Good (f : Int → Int) : Prop := ∀ t : Int, 0 ≤ t → f t % 2 ≠ f (t+2) % 2

def sumTo (g : Nat → Int) : Nat → Int
  | 0 => g 0
  | k+1 => sumTo g k + g (k+1)

/-- The number of ones after deleting i letters on the left and j on the right. -/
def win (n : Nat) (p : Path) (i j : Nat) : Int := p n - p i - back n p j

def score (f : Int → Int) (n : Nat) (p : Path) (k : Nat) : Int :=
  sumTo (fun i => f (win n p i (k-i))) k

def bit (f : Int → Int) (n : Nat) (p : Path) (k : Nat) : Int :=
  score f n p k % 2

/-- Can the test separate every deck if one reads all positive window lengths? -/
def Universal (f : Int → Int) : Prop :=
  ∀ (n : Nat) (p q : Path), Binary n p → Binary n q → Deck n p q →
    (∀ k, k < n → bit f n p k = bit f n q k) → Alike n p q

def pair (f : Int → Int) (n : Nat) (p : Path) (i j : Nat) : Int :=
  f (win n p i j) + f (win n p j i)

/-! ## Pairing a length's windows with their reflected positions -/

private theorem sum_congr {g h : Nat → Int} {k : Nat}
    (he : ∀ i, i ≤ k → g i = h i) : sumTo g k = sumTo h k := by
  induction k with
  | zero => exact he 0 (by omega)
  | succ k ih =>
    rw [sumTo, sumTo, ih (fun i hi => he i (by omega)), he (k+1) (by omega)]

private theorem sum_shift (g : Nat → Int) (k : Nat) :
    sumTo g (k+1) = g 0 + sumTo (fun i => g (i+1)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sumTo, ih, sumTo]
    omega

private theorem sum_reflect (g : Nat → Int) (k : Nat) :
    sumTo (fun i => g (k-i)) k = sumTo g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sum_shift, sumTo]
    have he : sumTo (fun i => g (k+1-(i+1))) k = sumTo (fun i => g (k-i)) k :=
      sum_congr (fun i _ => congrArg g (by omega))
    rw [he, ih, Nat.sub_zero, Int.add_comm]

private theorem sum_add (g h : Nat → Int) (k : Nat) :
    sumTo (fun i => g i + h i) k = sumTo g k + sumTo h k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sumTo, ih, sumTo, sumTo]; omega

private theorem sum_sub (g h : Nat → Int) (k : Nat) :
    sumTo (fun i => g i - h i) k = sumTo g k - sumTo h k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sumTo, ih, sumTo, sumTo]; omega

private theorem sum_spike (a k : Nat) (v : Int) :
    sumTo (fun i => if i = a then v else 0) k = if a ≤ k then v else 0 := by
  induction k with
  | zero => rw [sumTo]; split <;> split <;> omega
  | succ k ih => rw [sumTo, ih]; split <;> split <;> split <;> omega

theorem pair_symm (f : Int → Int) (n : Nat) (p : Path) (i j : Nat) :
    pair f n p i j = pair f n p j i := Int.add_comm _ _

private theorem sum_pair (f : Int → Int) (n k : Nat) (p : Path) :
    sumTo (fun i => pair f n p i (k-i)) k = score f n p k + score f n p k := by
  let g := fun i => f (win n p i (k-i))
  have he : sumTo (fun i => pair f n p i (k-i)) k =
      sumTo (fun i => g i + g (k-i)) k := by
    apply sum_congr
    intro i hi
    simp only [pair, g, Nat.sub_sub_self hi]
  rw [he, sum_add, sum_reflect]
  rfl

theorem score_eq_of_pairs {n k : Nat} {p q : Path} {f : Int → Int}
    (h : ∀ i j, i+j=k → pair f n p i j = pair f n q i j) :
    score f n p k = score f n q k := by
  have he : sumTo (fun i => pair f n p i (k-i)) k =
      sumTo (fun i => pair f n q i (k-i)) k :=
    sum_congr (fun i hi => h i (k-i) (by omega))
  rw [sum_pair, sum_pair] at he
  omega

/-- If just one reflected pair can change, its difference is the entire score change. -/
theorem score_diff {n k a b : Nat} {p q : Path} {f : Int → Int}
    (hab : a < b) (hk : k = a+b)
    (h : ∀ i j, i+j=k → i ≠ a → i ≠ b → pair f n p i j = pair f n q i j) :
    score f n p k - score f n q k = pair f n p a b - pair f n q a b := by
  let v := pair f n p a b - pair f n q a b
  have he : sumTo (fun i => pair f n p i (k-i) - pair f n q i (k-i)) k =
      sumTo (fun i => (if i = a then v else 0) + (if i = b then v else 0)) k := by
    apply sum_congr
    intro i hi
    by_cases ia : i = a
    · simp only [ia, ite_true, ite_eq_right (show a ≠ b by omega), show k-a=b by omega,
        Int.add_zero, v]
    by_cases ib : i = b
    · simp only [ib, ite_true, ite_eq_right (show b ≠ a by omega), show k-b=a by omega,
        Int.zero_add, v]
      rw [pair_symm f n p b a, pair_symm f n q b a]
    rw [ite_eq_right ia, ite_eq_right ib, h i (k-i) (by omega) ia ib]
    omega
  rw [sum_sub, sum_pair, sum_pair, sum_add, sum_spike, sum_spike,
    ite_eq_left (show a ≤ k by omega), ite_eq_left (show b ≤ k by omega)] at he
  unfold v at he
  omega

/-! ## Locating the first disagreement -/

variable {n a b i j k : Nat} {p q z : Path} {f : Int → Int}

/-- A new run of unequal end counts starts at i in the first half. -/
def Start (n : Nat) (p : Path) (i : Nat) : Prop :=
  0 < i ∧ 2*i ≤ n ∧ p (i-1) = back n p (i-1) ∧ p i ≠ back n p i

def Anchor (n : Nat) (p : Path) (a : Nat) : Prop :=
  Start n p a ∧ ∀ i, i < a → p i = back n p i

/-- A probe reads the windows of length n-(a+b). -/
def Probe (n : Nat) (p : Path) (a b : Nat) : Prop :=
  Anchor n p a ∧ a < b ∧ Start n p b

def First (n : Nat) (p q : Path) (i : Nat) : Prop :=
  i ≤ n ∧ p i ≠ q i ∧ ∀ j, j < i → p j = q j

theorem Binary.rev (hp : Binary n p) : Binary n (back n p) := by
  constructor
  · simp [back]
  intro i hi
  have e := hp.2 (n-(i+1)) (by omega)
  rw [show n-(i+1)+1 = n-i by omega] at e
  unfold back
  omega

theorem Binary.invol (hp : Binary n p) (hi : i ≤ n) : back n (back n p) i = p i := by
  simp [back, Nat.sub_sub_self hi, hp.1]
  omega

theorem Binary.mono (hp : Binary n p) (h : i ≤ j) (hj : j ≤ n) : p i ≤ p j := by
  induction j with
  | zero => rw [show i = 0 by omega]; omega
  | succ j ih =>
    by_cases hij : i = j+1
    · rw [hij]; omega
    have := ih (by omega) (by omega)
    have := hp.2 j (by omega)
    omega

theorem Binary.nonneg (hp : Binary n p) (h : i+j ≤ n) : 0 ≤ win n p i j := by
  have := hp.mono (i := i) (j := n-j) (by omega) (by omega)
  unfold win back
  omega

theorem Deck.total (d : Deck n p q) (hp : Binary n p) (hq : Binary n q) : p n = q n := by
  have h := d n (by omega)
  simp [back, hp.1, hq.1] at h
  exact h

theorem Deck.rev (d : Deck n p q) (hq : Binary n q) : Deck n p (back n q) := by
  intro i hi
  rw [hq.invol hi]
  exact (d i hi).symm

theorem Deck.trans (d : Deck n p q) (e : Deck n q z) : Deck n p z := by
  intro i hi
  have := d i hi
  have := e i hi
  omega

theorem Deck.tie (d : Deck n p q) (hi : i ≤ n) :
    p i = back n p i ↔ q i = back n q i := by
  have := d i hi
  omega

theorem Deck.start (d : Deck n p q) (hs : Start n p i) : Start n q i := by
  obtain ⟨h,hh,ht,hu⟩ := hs
  exact ⟨h,hh,(d.tie (by omega)).mp ht, fun e => hu ((d.tie (by omega)).mpr e)⟩

theorem Deck.probe (d : Deck n p q) (hs : Probe n p a b) : Probe n q a b := by
  obtain ⟨⟨ha,he⟩,hab,hb⟩ := hs
  have := ha.2.1
  exact ⟨⟨d.start ha,fun i hi => (d.tie (by omega)).mp (he i hi)⟩,hab,d.start hb⟩

theorem Deck.straight (d : Deck n p q) (hi : i ≤ n) (he : p i = q i) :
    back n p i = back n q i := by
  have := d i hi
  omega

theorem Deck.cross (d : Deck n p q) (hi : i ≤ n) (he : p i = back n q i) :
    back n p i = q i := by
  have := d i hi
  omega

theorem first_or_equal (n : Nat) (p q : Path) :
    (∃ i, First n p q i) ∨ ∀ j, j ≤ n → p j = q j := by
  induction n with
  | zero =>
    by_cases h : p 0 = q 0
    · exact .inr (fun j hj => by rw [show j = 0 by omega]; exact h)
    exact .inl ⟨0, by omega, h, fun j hj => by omega⟩
  | succ n ih =>
    rcases ih with ⟨i,hi,hu,he⟩ | he
    · exact .inl ⟨i,by omega,hu,he⟩
    by_cases h : p (n+1) = q (n+1)
    · right
      intro j hj
      by_cases hjn : j = n+1
      · rw [hjn]; exact h
      exact he j (by omega)
    exact .inl ⟨n+1,by omega,h,fun j hj => he j (by omega)⟩

/-- Two unequal end counts cannot switch tracks in a single binary step
unless their predecessors coincided. -/
theorem First.start (h : First n p q i) (hp : Binary n p) (hq : Binary n q)
    (d : Deck n p q) : Start n p i := by
  obtain ⟨hi,hu,he⟩ := h
  have ht := d.total hp hq
  have h0 : 0 < i := by
    by_cases hh : i = 0
    · rw [hh, hp.1, hq.1] at hu; contradiction
    omega
  have half : 2*i ≤ n := by
    by_cases hh : n-i < i
    · have hback := d.straight (by omega) (he (n-i) hh)
      unfold back at hback
      rw [Nat.sub_sub_self hi] at hback
      omega
    omega
  have hc := (d i hi).resolve_left (fun e => hu e.1)
  have he' := he (i-1) (by omega)
  have hb' := d.straight (by omega) he'
  have step : ∀ u, Binary n u → u i = u (i-1) ∨ u i = u (i-1) + 1 := by
    intro u h
    have e := h.2 (i-1) (by omega)
    rw [show i-1+1=i by omega] at e
    exact e
  have sp := step p hp
  have sq := step q hq
  have sr := step _ hp.rev
  have ss := step _ hq.rev
  exact ⟨h0,half,by omega,by omega⟩

theorem Start.unit (h : Start n p i) (hp : Binary n p) :
    p i = back n p i + 1 ∨ back n p i = p i + 1 := by
  obtain ⟨hi,hh,he,hu⟩ := h
  have sp := hp.2 (i-1) (by omega)
  have sb := hp.rev.2 (i-1) (by omega)
  rw [show i-1+1=i by omega] at sp sb
  omega

/-! ## The single pair that decides a bit -/

theorem Probe.bound (h : Probe n p a b) : a+b < n := by
  have := h.2.2.2.1
  have := h.2.1
  omega

theorem Probe.unique (h : Probe n p a b) (h' : Probe n p i j) : a = i := by
  have ha := h.1.1.2.2.2
  have hi := h'.1.1.2.2.2
  by_cases e : a < i
  · exact False.elim (ha (h'.1.2 a e))
  by_cases e' : i < a
  · exact False.elim (hi (h.1.2 i e'))
  omega

private theorem matching_pair (ht : p n = q n) (d : Deck n p q)
    (hi : i ≤ n) (hj : j ≤ n)
    (e : (p i = q i ∧ p j = q j) ∨ (p i = back n q i ∧ p j = back n q j)) :
    pair f n p i j = pair f n q i j := by
  unfold pair win
  rcases e with ⟨ei,ej⟩ | ⟨ei,ej⟩
  · rw [ht,ei,ej,d.straight hi ei,d.straight hj ej]
  · rw [ht,ei,ej,d.cross hi ei,d.cross hj ej,Int.add_comm]
    congr 2 <;> omega

/-- If one index is before the first unequal layer, either orientation works.
Otherwise both indices must be before the first mismatch, apart from {a,b}. -/
private theorem before_pair (hp : Binary n p) (hq : Binary n q) (d : Deck n p q)
    (h : Probe n p a b) (e : ∀ t, t < b → p t = q t)
    (hs : i+j ≤ a+b) (hex : i+j = a+b → i ≠ a ∧ i ≠ b) :
    pair f n p i j = pair f n q i j := by
  have := h.bound
  have hi : i ≤ n := by omega
  have hj : j ≤ n := by omega
  apply matching_pair (d.total hp hq) d hi hj
  by_cases li : i < a
  · have et := h.1.2 i li
    have := d i hi
    have := d j hj
    omega
  by_cases lj : j < a
  · have et := h.1.2 j lj
    have := d i hi
    have := d j hj
    omega
  left
  exact ⟨e i (by omega),e j (by omega)⟩

theorem longer_equal (hp : Binary n p) (hq : Binary n q) (d : Deck n p q)
    (h : Probe n p a b) (e : ∀ t, t < b → p t = q t) (hk : k < a+b) :
    score f n p k = score f n q k := by
  apply score_eq_of_pairs
  intro i j hij
  exact before_pair hp hq d h e (by omega) (by omega)

/-- A pair of adjacent choices on each side produces either two middle weights
or one each of the extreme weights. This is the only use of the test condition. -/
private theorem diamond {x y u v : Int} (hf : Good f)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : x+y=u+v) (ha : x=u+1 ∨ u=x+1) (hb : x=v+1 ∨ v=x+1) :
    (f x + f y) % 2 ≠ (f u + f v) % 2 := by
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · have he := hf y hy
    rw [show x = y+2 by omega, show v = u by omega]
    omega
  · have he := hf u hu
    rw [show v = u+2 by omega, show y = x by omega]
    omega
  · have he := hf v hv
    rw [show u = v+2 by omega, show y = x by omega]
    omega
  · have he := hf x hx
    rw [show y = x+2 by omega, show v = u by omega]
    omega

theorem probe_separates (hf : Good f) (hp : Binary n p) (hq : Binary n q)
    (d : Deck n p q) (h : Probe n p a b) (hb : First n p q b) :
    bit f n p (a+b) ≠ bit f n q (a+b) := by
  have hs := h.bound
  have ht := d.total hp hq
  have ea := hb.2.2 a h.2.1
  have ea' := d.straight (by omega) ea
  have eb := (d b hb.1).resolve_left (fun e => hb.2.1 e.1)
  have ua := h.1.1.unit hp
  have ub := h.2.2.unit hp
  have delta : score f n p (a+b) - score f n q (a+b) =
      pair f n p a b - pair f n q a b := by
    apply score_diff h.2.1 rfl
    intro i j hij hi hj
    exact before_pair hp hq d h hb.2.2 (by omega) (fun _ => ⟨hi,hj⟩)
  have diff : pair f n p a b % 2 ≠ pair f n q a b % 2 := by
    apply diamond hf (hp.nonneg (by omega)) (hp.nonneg (by omega))
      (hq.nonneg (by omega)) (hq.nonneg (by omega)) <;> unfold win <;> omega
  unfold bit
  omega

theorem score_rev (hp : Binary n p) (hk : k ≤ n) :
    score f n p k = score f n (back n p) k := by
  have d : Deck n p p := fun _ _ => .inl ⟨rfl,rfl⟩
  apply score_eq_of_pairs
  intro i j hij
  apply matching_pair ((d.rev hp).total hp hp.rev) (d.rev hp) (by omega) (by omega)
  exact .inr ⟨(hp.invol (by omega)).symm,(hp.invol (by omega)).symm⟩

theorem aligned (hf : Good f) (hp : Binary n p) (hq : Binary n q)
    (d : Deck n p q) (ha : First n p (back n q) a) (hb : First n p q b)
    (hab : a < b) : Probe n p a b ∧ bit f n p (a+b) ≠ bit f n q (a+b) := by
  have h : Probe n p a b := by
    refine ⟨⟨ha.start hp hq.rev (d.rev hq),?_⟩,hab,hb.start hp hq d⟩
    intro i hi
    have l := hb.2.2 i (by omega)
    have r := ha.2.2 i hi
    exact r.trans (d.straight (by have := ha.1; omega) l).symm
  exact ⟨h,probe_separates hf hp hq d h hb⟩

/-- Sufficiency using only first-half excursion starts after the anchor. -/
theorem recover (hf : Good f) (hp : Binary n p) (hq : Binary n q) (d : Deck n p q)
    (bits : ∀ a b, Probe n p a b → bit f n p (a+b) = bit f n q (a+b)) :
    Alike n p q := by
  rcases first_or_equal n p q with ⟨b,hb⟩ | he
  · rcases first_or_equal n p (back n q) with ⟨a,ha⟩ | he
    · have hne : a ≠ b := by
        intro e
        subst a
        rcases d b hb.1 with h|h
        · exact hb.2.1 h.1
        exact ha.2.1 h.1
      by_cases hab : a < b
      · obtain ⟨h,hu⟩ := aligned hf hp hq d ha hb hab
        exact False.elim (hu (bits a b h))
      have hb' : First n p (back n (back n q)) b := by
        refine ⟨hb.1,by rw [hq.invol hb.1]; exact hb.2.1,?_⟩
        intro i hi
        rw [hq.invol (by have := hb.1; omega)]
        exact hb.2.2 i hi
      obtain ⟨h,hu⟩ := aligned hf hp hq.rev (d.rev hq) hb' ha (by omega)
      have e := bits b a h
      unfold bit at e hu
      rw [← score_rev hq (by have := h.bound; omega)] at hu
      exact False.elim (hu e)
    exact .inr he
  exact .inl he

/-! ## Necessity of the two-step condition

For m ≥ 3 the two words below have zeros at 2, c, 2m.  Moving the middle
zero from m+1 to m changes the observable multiset only at length m−1.
-/

private def threeZeros (m c : Nat) : Path := fun i =>
  if i ≤ 1 then (i : Int) else if i < c then (i : Int) - 1
  else if i < 2*m then (i : Int) - 2 else (i : Int) - 3

private theorem threeZeros_binary {m c : Nat} (hc : 3 ≤ c) (hc' : c < 2*m) :
    Binary (2*m) (threeZeros m c) := by
  refine ⟨by simp [threeZeros], ?_⟩
  intro i hi
  unfold threeZeros
  omega

private abbrev leftWord (m : Nat) := threeZeros m (m+1)
private abbrev rightWord (m : Nat) := threeZeros m m

private theorem threeZeros_total {m c : Nat} (hm : 3 ≤ m) (hc : c ≤ 2*m) :
    threeZeros m c (2*m) = (2*m : Int) - 3 := by
  unfold threeZeros
  omega

private theorem middle_values {m : Nat} (hm : 3 ≤ m) :
    leftWord m m = (m : Int) - 1 ∧ rightWord m m = (m : Int) - 2 ∧
    back (2*m) (leftWord m) m = (m : Int) - 2 ∧
    back (2*m) (rightWord m) m = (m : Int) - 1 := by
  have hp : leftWord m m = (m : Int) - 1 := by
    unfold leftWord threeZeros
    omega
  have hq : rightWord m m = (m : Int) - 2 := by
    unfold rightWord threeZeros
    omega
  refine ⟨hp, hq, ?_⟩
  unfold back
  rw [show 2*m-m=m by omega, hp, hq]
  unfold leftWord rightWord
  rw [threeZeros_total hm (by omega), threeZeros_total hm (by omega)]
  omega

private theorem off_middle {m i : Nat} (hi : i ≠ m) :
    leftWord m i = rightWord m i := by
  unfold leftWord rightWord threeZeros
  omega

private theorem off_middle_back {m i : Nat} (hm : 3 ≤ m) (hi : i ≠ m) :
    back (2*m) (leftWord m) i = back (2*m) (rightWord m) i := by
  unfold back
  rw [off_middle (show 2*m ≠ m by omega), off_middle (show 2*m-i ≠ m by omega)]

private theorem threeZeros_deck {m : Nat} (hm : 3 ≤ m) :
    Deck (2*m) (leftWord m) (rightWord m) := by
  intro i _
  by_cases hi : i = m
  · subst i
    right
    obtain ⟨a,b,c,d⟩ := middle_values hm
    omega
  · exact Or.inl ⟨off_middle hi, off_middle_back hm hi⟩

private theorem first_values {m : Nat} (hm : 3 ≤ m) :
    leftWord m 1 = 1 ∧ rightWord m 1 = 1 ∧
    back (2*m) (leftWord m) 1 = 0 ∧ back (2*m) (rightWord m) 1 = 0 := by
  rw [off_middle_back hm (show 1 ≠ m by omega)]
  unfold back leftWord rightWord
  rw [threeZeros_total hm (by omega)]
  unfold threeZeros
  omega

private theorem threeZeros_distinct {m : Nat} (hm : 3 ≤ m) :
    ¬ Alike (2*m) (leftWord m) (rightWord m) := by
  rintro (eq | rev)
  · obtain ⟨a,b,_⟩ := middle_values hm
    specialize eq m (by omega)
    omega
  · obtain ⟨a,_,_,b⟩ := first_values hm
    specialize rev 1 (by omega)
    omega

private theorem short_equal {m i : Nat} (hm : 3 ≤ m) (hi : i < m) (hne : i ≠ 1) :
    leftWord m i = back (2*m) (leftWord m) i := by
  unfold back leftWord
  rw [threeZeros_total hm (by omega)]
  unfold threeZeros
  omega

private theorem middle_short (f : Int → Int) {m i : Nat} (hm : 3 ≤ m)
    (hi : i < m) (hne : i ≠ 1) :
    pair f (2*m) (leftWord m) m i = pair f (2*m) (rightWord m) m i := by
  obtain ⟨a,b,c,d⟩ := middle_values hm
  have h : i ≠ m := by omega
  unfold pair win
  rw [a, b, c, d, ← off_middle h, ← off_middle_back hm h,
    ← short_equal hm hi hne, off_middle (show 2*m ≠ m by omega), Int.add_comm]
  congr 2 <;> omega

/-- Every deletion pair other than {1,m} has the same two counts, up to order. -/
private theorem ordinary_pair (f : Int → Int) {m i j : Nat} (hm : 3 ≤ m)
    (hk : i+j < 2*m) (h₁ : i = m → j ≠ 1) (h₂ : j = m → i ≠ 1) :
    pair f (2*m) (leftWord m) i j = pair f (2*m) (rightWord m) i j := by
  by_cases hi : i = m
  · subst i
    exact middle_short f hm (by omega) (h₁ rfl)
  by_cases hj : j = m
  · subst j
    have H := middle_short f hm (show i < m by omega) (h₂ rfl)
    unfold pair at H ⊢
    rw [Int.add_comm] at H
    rw [H, Int.add_comm]
  unfold pair win
  rw [off_middle (show 2*m ≠ m by omega), off_middle hi, off_middle hj,
    off_middle_back hm hi, off_middle_back hm hj]

/-- The exceptional pair has counts (t+1,t+1) against (t,t+2), t=m−3. -/
private theorem exceptional_pair (f : Int → Int) {m : Nat} {t : Int}
    (hm : 3 ≤ m) (ht : t = (m : Int) - 3) :
    pair f (2*m) (leftWord m) 1 m - pair f (2*m) (rightWord m) 1 m =
    f (t+1) + f (t+1) - (f t + f (t+2)) := by
  obtain ⟨a,b,c,d⟩ := middle_values hm
  obtain ⟨a',b',c',d'⟩ := first_values hm
  have lp : leftWord m (2*m) = (2*m : Int) - 3 := threeZeros_total hm (by omega)
  have rp : rightWord m (2*m) = (2*m : Int) - 3 := threeZeros_total hm (by omega)
  have h₁ : win (2*m) (leftWord m) 1 m = t+1 := by unfold win; omega
  have h₂ : win (2*m) (leftWord m) m 1 = t+1 := by unfold win; omega
  have h₃ : win (2*m) (rightWord m) 1 m = t := by unfold win; omega
  have h₄ : win (2*m) (rightWord m) m 1 = t+2 := by unfold win; omega
  unfold pair
  rw [h₁, h₂, h₃, h₄]

/-- A failed two-step test supplies an explicit obstruction of length 2t+6. -/
theorem universal_good {f : Int → Int} (h : Universal f) : Good f := by
  intro t ht bad
  let m := t.toNat + 3
  have hm : 3 ≤ m := by unfold m; omega
  have he : t = (m : Int) - 3 := by unfold m; omega
  apply threeZeros_distinct hm
  apply h _ _ _ (threeZeros_binary (by omega) (by omega))
    (threeZeros_binary (by omega) (by omega)) (threeZeros_deck hm)
  intro k hk
  unfold bit
  change score f (2*m) (leftWord m) k % 2 = score f (2*m) (rightWord m) k % 2
  by_cases hk' : k = 1+m
  · have H : score f (2*m) (leftWord m) k - score f (2*m) (rightWord m) k =
        pair f (2*m) (leftWord m) 1 m - pair f (2*m) (rightWord m) 1 m := by
      apply score_diff (by omega) hk'
      intro i j hij hi hj
      apply ordinary_pair f hm <;> omega
    rw [exceptional_pair f hm he] at H
    omega
  · apply congrArg (fun z : Int => z % 2)
    apply score_eq_of_pairs
    intro i j hij
    apply ordinary_pair f hm <;> omega

/-- Complete classification for a single weight test used at all lengths. -/
theorem classification (f : Int → Int) : Universal f ↔ Good f := by
  refine ⟨universal_good, ?_⟩
  intro hf n p q hp hq d bits
  exact recover hf hp hq d (fun a b h => bits (a+b) h.bound)

/-- Take the second least significant bit of the window weight. -/
def secondBit (w : Int) : Int := w / 2 % 2

theorem secondBit_good : Good secondBit := by
  intro t _
  unfold secondBit
  omega

/-! ## Exactly four Boolean patterns on nonnegative weights -/

def rule (u v w : Int) : Int :=
  ((if w % 2 = 0 then u else v) + w / 2) % 2

theorem rule_good (u v : Int) : Good (rule u v) := by
  intro t _
  have e : (t+2) % 2 = t % 2 := by omega
  unfold rule
  rw [e]
  split <;> omega

/-- Only the parities at zero and one are free. -/
theorem four_rules (f : Int → Int) :
    Universal f ↔ ∀ w : Int, 0 ≤ w → f w % 2 = rule (f 0 % 2) (f 1 % 2) w := by
  rw [classification]
  let g := rule (f 0 % 2) (f 1 % 2)
  have hg : Good g := rule_good _ _
  constructor
  · intro hf w hw
    suffices h : ∀ i : Nat, f i % 2 = g i by
      have e := h w.toNat
      rw [show (↑w.toNat : Int) = w by omega] at e
      exact e
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases small : i < 2
      · have : i = 0 ∨ i = 1 := by omega
        rcases this with z|z <;> subst i <;> simp [g,rule]
      have h := ih (i-2) (by omega)
      have h1 := hf (↑(i-2 : Nat)) (by omega)
      have h2 := hg (↑(i-2 : Nat)) (by omega)
      rw [show (↑(i-2 : Nat) : Int)+2 = ↑i by omega] at h1 h2
      have b : g i = g i % 2 := by unfold g rule; omega
      omega
  intro h w hw
  have e := hg w hw
  rw [h w hw,h (w+2) (by omega)]
  change g w ≠ g (w+2)
  exact fun eq => e (congrArg (fun x : Int => x % 2) eq)

/-! ## Every assignment of the selected bits is attainable -/

/-- Exchange the two tracks on the central interval [b,n-b]. -/
def flip (n b : Nat) (p : Path) (i : Nat) : Int :=
  if b ≤ i ∧ i+b ≤ n then back n p i else p i

theorem flip_binary (hp : Binary n p) (h : Start n p b) : Binary n (flip n b p) := by
  obtain ⟨hb,hh,ht,_⟩ := h
  have ht' : p (n-(b-1)) = back n p (n-(b-1)) := by
    unfold back at ht ⊢
    rw [Nat.sub_sub_self (by omega : b-1 ≤ n)]
    omega
  constructor
  · rw [flip, ite_eq_right (by omega)]
    exact hp.1
  intro i hi
  have l := hp.2 i hi
  have r := hp.rev.2 i hi
  unfold flip
  by_cases e : i = b-1
  · rw [← e] at ht
    omega
  by_cases e' : i+1 = n-(b-1)
  · rw [← e'] at ht'
    omega
  omega

theorem flip_deck (h : Start n p b) : Deck n p (flip n b p) := by
  have hb := h.1
  intro i hi
  have ht : flip n b p n = p n := by rw [flip, ite_eq_right (by omega)]
  have he : back n (flip n b p) i = p n - flip n b p (n-i) := by
    rw [back,ht]
  rw [he]
  by_cases e : b ≤ i ∧ i+b ≤ n
  · right
    unfold flip
    rw [ite_eq_left e, ite_eq_left (by omega)]
    unfold back
    rw [Nat.sub_sub_self hi]
    omega
  left
  rw [flip, ite_eq_right e, flip, ite_eq_right (by omega)]
  exact ⟨rfl,rfl⟩

theorem flip_first (h : Start n p b) : First n p (flip n b p) b := by
  obtain ⟨_,hh,_,hu⟩ := h
  refine ⟨by omega,?_,?_⟩
  · rw [flip, ite_eq_left (by omega)]
    exact hu
  intro j hj
  rw [flip, ite_eq_right (by omega)]

theorem flip_changes (hf : Good f) (hp : Binary n p) (h : Probe n p a b) :
    bit f n p (a+b) ≠ bit f n (flip n b p) (a+b) ∧
    ∀ k, k < a+b → bit f n p k = bit f n (flip n b p) k := by
  have hq := flip_binary hp h.2.2
  have d := flip_deck h.2.2
  have e := flip_first h.2.2
  refine ⟨probe_separates hf hp hq d h e,?_⟩
  intro k hk
  unfold bit
  rw [longer_equal hp hq d h e.2.2 hk]

/-! ## Selecting the coordinates from the deck -/

instance (n : Nat) (p : Path) (i : Nat) : Decidable (Start n p i) := by
  unfold Start
  infer_instance

instance (n : Nat) (p : Path) (a : Nat) : Decidable (Anchor n p a) := by
  unfold Anchor
  infer_instance

instance (n : Nat) (p : Path) (a b : Nat) : Decidable (Probe n p a b) := by
  unfold Probe
  infer_instance

/-- Distinct deletion counts, in increasing order. The actual lengths are n-k. -/
def selected (n : Nat) (p : Path) : List Nat :=
  (List.range n).filter fun k =>
    (List.range n).any (fun a => decide (Probe n p a (k-a)))

theorem selected_iff : k ∈ selected n p ↔ ∃ a b, Probe n p a b ∧ k = a+b := by
  simp only [selected,List.mem_filter,List.mem_range,List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨_,a,_,h⟩
    exact ⟨a,k-a,h,by have := h.2.1; omega⟩
  rintro ⟨a,b,h,hk⟩
  have := h.bound
  refine ⟨by omega,a,by omega,?_⟩
  rw [show k-a=b by omega]
  exact h

/-! ## An executable decoder, starting from the lower count at each depth -/

/-- This input can be read directly from the unordered pairs. -/
def lower (n : Nat) (p : Path) : Path := fun i => min (p i) (back n p i)

theorem lower_binary (hp : Binary n p) : Binary n (lower n p) := by
  constructor
  · simp [lower,hp.1,hp.rev.1]
  intro i hi
  have := hp.2 i hi
  have := hp.rev.2 i hi
  unfold lower
  simp only [Int.min_def]
  omega

theorem lower_deck (hp : Binary n p) : Deck n p (lower n p) := by
  intro i hi
  have h : lower n p n = p n := by simp [lower,back,hp.1]
  have e : back n (lower n p) i = p n - lower n p (n-i) := by rw [back,h]
  rw [e]
  unfold lower back
  rw [Nat.sub_sub_self hi]
  simp only [Int.min_def]
  omega

/-- Look up a possible probe for a given later excursion start. -/
def query (n : Nat) (base : Path) (b : Nat) : Option Nat :=
  (List.range n).find? fun a => decide (Probe n base a b)

theorem query_some {base : Path} (h : query n base b = some a) : Probe n base a b :=
  of_decide_eq_true (List.find?_some (p := fun i => decide (Probe n base i b)) h)

theorem query_none {base : Path} (h : query n base b = none) (u : Probe n base a b) :
    False := by
  have := u.bound
  exact List.find?_eq_none.mp h a (List.mem_range.mpr (by omega)) (decide_eq_true u)

/-- At each step fix the indicated bit, never revisiting an earlier decision.
The base is a valid prefix path read from a deck, for instance its lower counts. -/
def build (f : Int → Int) (n : Nat) (base : Path) (target : Nat → Int) : Nat → Path
  | 0 => base
  | t+1 =>
    let q := build f n base target t
    match query n base (t+1) with
    | none => q
    | some a =>
      if bit f n q (a+(t+1)) = target (a+(t+1)) % 2 then q else flip n (t+1) q

theorem build_spec (hf : Good f) (hp : Binary n p) (target : Nat → Int) (t : Nat) :
    let q := build f n p target t
    Binary n q ∧ Deck n p q ∧
      ∀ a b, Probe n p a b → b ≤ t → bit f n q (a+b) = target (a+b) % 2 := by
  induction t with
  | zero =>
    exact ⟨hp,fun _ _ => .inl ⟨rfl,rfl⟩,fun a b u h0 => by have := u.2.1; omega⟩
  | succ t ih =>
    obtain ⟨hq,d,he⟩ := ih
    simp only [build]
    cases e : query n p (t+1) with
    | none =>
      refine ⟨hq,d,?_⟩
      intro i j u hj
      by_cases last : j = t+1
      · subst j; exact False.elim (query_none e u)
      exact he i j u (by omega)
    | some a =>
      have h := query_some e
      dsimp only
      split
      · rename_i ok
        refine ⟨hq,d,?_⟩
        intro i j u hj
        have eq := u.unique h
        subst i
        by_cases last : j = t+1
        · subst j; exact ok
        exact he a j u (by omega)
      · rename_i hu
        have h' := d.probe h
        obtain ⟨change,keep⟩ := flip_changes hf hq h'
        refine ⟨flip_binary hq h'.2.2, d.trans (flip_deck h'.2.2),?_⟩
        intro i j u hj
        have eq := u.unique h
        subst i
        by_cases last : j = t+1
        · subst j
          unfold bit at change hu ⊢
          omega
        rw [← keep (a+j) (by omega)]
        exact he a j u (by omega)

/-- The target uses deletion indices k rather than lengths n-k. -/
def decode (f : Int → Int) (n : Nat) (low : Path) (target : Nat → Int) : Path :=
  build f n low target n

/-- Recovery needs only the smaller end count at each depth and the selected bits.
Unselected target entries may be arbitrary. -/
theorem decode_correct (hf : Good f) (hp : Binary n p) (target : Nat → Int)
    (ht : ∀ k ∈ selected n p, target k % 2 = bit f n p k) :
    Binary n (decode f n (lower n p) target) ∧ Alike n p (decode f n (lower n p) target) := by
  obtain ⟨hq,d,e⟩ := build_spec hf (lower_binary hp) target n
  have dl := lower_deck hp
  refine ⟨hq,recover hf hp hq (dl.trans d) ?_⟩
  intro a b h
  exact (ht (a+b) (selected_iff.mpr ⟨a,b,h,rfl⟩)).symm.trans
    (e a b (dl.probe h) (by have := h.bound; omega)).symm

/-- Every prescribed bit string occurs on the given deck. -/
theorem attain (hf : Good f) (hp : Binary n p) (target : Nat → Int) :
    ∃ q, Binary n q ∧ Deck n p q ∧
      ∀ a b, Probe n p a b → bit f n q (a+b) = target (a+b) % 2 := by
  obtain ⟨hq,d,e⟩ := build_spec hf hp target n
  exact ⟨_,hq,d,fun a b h => e a b h (by have := h.bound; omega)⟩

/-! ## Information lower bound -/

theorem Alike.same_bit (h : Alike n p q) (hq : Binary n q)
    (hk : k ≤ n) : bit f n p k = bit f n q k := by
  have eq : ∀ z, (∀ i, i ≤ n → p i = z i) → score f n p k = score f n z k := by
    intro z he
    unfold score
    apply sum_congr
    intro i hi
    unfold win back
    rw [he n (by omega),he i (by omega),he (n-(k-i)) (by omega)]
  unfold bit
  rcases h with he|he
  · exact eq q he ▸ rfl
  rw [eq _ he,← score_rev hq hk]

theorem Deck.symm (h : Deck n p q) : Deck n q p := by
  intro i hi
  have := h i hi
  omega

/-- The selected coordinates give exactly the equivalence classes on a fixed deck. -/
theorem fixed_deck (hf : Good f) (hq : Binary n q) (hz : Binary n z)
    (dq : Deck n p q) (dz : Deck n p z) :
    Alike n q z ↔ ∀ k ∈ selected n p, bit f n q k = bit f n z k := by
  constructor
  · intro h k hk
    obtain ⟨a,b,u,rfl⟩ := selected_iff.mp hk
    exact h.same_bit hz (by have := u.bound; omega)
  intro h
  apply recover hf hq hz (dq.symm.trans dz)
  intro a b u
  exact h (a+b) (selected_iff.mpr ⟨a,b,dq.symm.probe u,rfl⟩)

private theorem split_length (L : List Nat) (g : Nat → Bool) :
    (L.filter g).length + (L.filter fun x => !(g x)).length = L.length := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    cases e : g x <;> simp [e] <;> omega

/-- A direct binary-tree count. No assumption of linearity or of a particular
type of measurements is made about the list of available labels. -/
private theorem capacity (readBit : Nat → Nat → Int) (L : List Nat) (hn : L.Nodup)
    (labels : List Nat)
    (covers : ∀ t : Nat → Int, ∃ v ∈ labels, ∀ k ∈ L, readBit v k = t k % 2) :
    2 ^ L.length ≤ labels.length := by
  induction L generalizing labels with
  | nil =>
    obtain ⟨v,hv,_⟩ := covers (fun _ => 0)
    exact List.length_pos_iff.mpr (List.ne_nil_of_mem hv)
  | cons x L ih =>
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp hn
    let g := fun v => decide (readBit v x = 1)
    have sub : ∀ w : Int, ∀ t : Nat → Int, ∃ v ∈ labels, readBit v x = w % 2 ∧
        ∀ k ∈ L, readBit v k = t k % 2 := by
      intro w t
      obtain ⟨v,hv,h⟩ := covers (fun k => if k=x then w else t k)
      refine ⟨v,hv,by simpa using h x (by simp),?_⟩
      intro k hk
      have ne : k ≠ x := fun e => hx (e ▸ hk)
      simpa [ne] using h k (List.mem_cons_of_mem _ hk)
    have left := ih hl (labels.filter g) (by
      intro t
      obtain ⟨v,hv,h1,h⟩ := sub 1 t
      exact ⟨v,List.mem_filter.mpr ⟨hv,by simp [g,h1]⟩,h⟩)
    have right := ih hl (labels.filter fun v => !(g v)) (by
      intro t
      obtain ⟨v,hv,h0,h⟩ := sub 0 t
      exact ⟨v,List.mem_filter.mpr ⟨hv,by simp [g,h0]⟩,h⟩)
    have := split_length labels g
    rw [List.length_cons,Nat.pow_succ]
    omega

/-- Any labelling that separates the reversal classes on this deck needs at
least 2^m labels, where m is the number of selected window lengths. -/
theorem label_bound (hp : Binary n p) (label : Path → Nat) (M : Nat)
    (bounded : ∀ q, Binary n q → Deck n p q → label q < M)
    (separates : ∀ q z, Binary n q → Binary n z → Deck n p q → Deck n p z →
      label q = label z → Alike n q z) :
    2 ^ (selected n p).length ≤ M := by
  classical
  let readBit := fun v k => if ∃ q, Binary n q ∧ Deck n p q ∧ label q = v ∧
      bit secondBit n q k = 1 then (1 : Int) else 0
  have hn : (selected n p).Nodup := List.nodup_range.sublist List.filter_sublist
  rw [← List.length_range (n := M)]
  apply capacity readBit _ hn
  intro t
  obtain ⟨q,hq,d,h⟩ := attain secondBit_good hp t
  refine ⟨label q,List.mem_range.mpr (bounded q hq d),?_⟩
  intro k hk
  obtain ⟨a,b,u,rfl⟩ := selected_iff.mp hk
  have e := h a b u
  unfold readBit
  split
  · rename_i h1
    obtain ⟨z,hz,dz,hl,hz1⟩ := h1
    have same := separates z q hz hq dz d hl
    have := (fixed_deck secondBit_good hz hq dz d).mp same (a+b) hk
    omega
  · rename_i h0
    have ne : bit secondBit n q (a+b) ≠ 1 := fun h1 => h0 ⟨q,hq,d,rfl,h1⟩
    omega

theorem minimum_bits (hp : Binary n p) (label : Path → Nat) (B : Nat)
    (bounded : ∀ q, Binary n q → Deck n p q → label q < 2 ^ B)
    (separates : ∀ q z, Binary n q → Binary n z → Deck n p q → Deck n p z →
      label q = label z → Alike n q z) :
    (selected n p).length ≤ B := by
  have h := label_bound hp label _ bounded separates
  by_cases e : B < (selected n p).length
  · have := Nat.pow_lt_pow_right (a := 2) (by omega) e
    omega
  omega

/-! ## Correspondence with ordinary letters, indexed from zero -/

def counts (x : Nat → Bool) : Path
  | 0 => 0
  | i+1 => counts x i + (x i).toInt

theorem counts_binary (x : Nat → Bool) (n : Nat) : Binary n (counts x) := by
  refine ⟨rfl,?_⟩
  intro i _
  rw [counts]
  cases x i <;> simp

def letter (p : Path) (i : Nat) : Bool := decide (p (i+1) = p i + 1)

theorem letter_counts (x : Nat → Bool) (i : Nat) : letter (counts x) i = x i := by
  unfold letter
  rw [counts]
  cases x i <;> simp <;> omega

theorem counts_letter {n : Nat} {p : Path} (hp : Binary n p) (i : Nat) (hi : i ≤ n) :
    counts (letter p) i = p i := by
  induction i with
  | zero => exact hp.1.symm
  | succ i ih =>
    rw [counts,ih (by omega)]
    have h := hp.2 i (by omega)
    unfold letter
    rcases h with e|e <;> simp [e,show p i ≠ p i + 1 by omega]

theorem letter_back {n i : Nat} (p : Path) (hi : i < n) :
    letter (back n p) i = letter p (n-1-i) := by
  unfold letter back
  rw [show n-1-i+1=n-i by omega,show n-(i+1)=n-1-i by omega]
  apply decide_eq_decide.mpr
  omega

/-- Equality of the data implies equality or reversal of the actual letters.
Only the values of x and y at indices 0 through n-1 matter. -/
theorem word_recovery {n : Nat} {x y : Nat → Bool} {f : Int → Int}
    (hf : Good f) (d : Deck n (counts x) (counts y))
    (h : ∀ k ∈ selected n (counts x), bit f n (counts x) k = bit f n (counts y) k) :
    (∀ i, i < n → x i = y i) ∨ (∀ i, i < n → x i = y (n-1-i)) := by
  have e : Alike n (counts x) (counts y) := recover hf (counts_binary x n)
    (counts_binary y n) d (fun a b u => h _ (selected_iff.mpr ⟨a,b,u,rfl⟩))
  rcases e with eq|rev
  · left
    intro i hi
    rw [← letter_counts x i,← letter_counts y i]
    unfold letter
    rw [eq i (by omega),eq (i+1) (by omega)]
  right
  intro i hi
  rw [← letter_counts x i,← letter_counts y (n-1-i),← letter_back (counts y) hi]
  unfold letter
  rw [rev i (by omega),rev (i+1) (by omega)]

end WindowBits
end

#print axioms WindowBits.classification
#print axioms WindowBits.word_recovery
#print axioms WindowBits.minimum_bits
#print axioms WindowBits.decode_correct
