-- What Must an Instrument Remember? Exact Historical Inference from a Finite Record
-- Foundations of Science • Online Resource 1
-- Scott Allen Cave
-- Matsqui Territory — Abbotsford, British Columbia, Canada
-- Scott@rook.ca

import Std

/-!
A recorder samples the visible state at every departure of a known deterministic
transport. A side label is available only to the final reader. The memory starts
in the same state on every run. A shared attainable endpoint gives a converse.
-/
namespace HistoricalRecovery

variable {S Z M : Type}

def pos (f : S → S) (s : S) : Nat → S
  | 0 => s
  | n+1 => f (pos f s n)

def memory (f : S → S) (u : S → M → M) (i : M) (s : S) : Nat → M
  | 0 => i
  | n+1 => u (pos f s n) (memory f u i s n)

def Proper (adm : S → Z → Prop) (c : S → M) : Prop :=
  ∀ s t z, adm s z → adm t z → c s = c t → s = t

def CanReadStart (f : S → S) (adm : S → Z → Prop) (i : M) : Prop :=
  ∃ (u : S → M → M) (d : S → M → Z → Option S),
    ∀ s z n, adm s z → d (pos f s n) (memory f u i s n) z = some s

def exchange [DecidableEq M] (i a m : M) : M :=
  if m = i then a else if m = a then i else m

theorem exchange_twice [DecidableEq M] (i a m : M) :
    exchange i a (exchange i a m) = m := by
  by_cases h : m = i
  · subst m
    by_cases k : a = i <;> simp [exchange, k]
  · by_cases k : m = a
    · subst m
      simp [exchange, h]
    · simp [exchange, h, k]

def localUpdate [DecidableEq M] (f : S → S) (c : S → M) (i : M)
    (x : S) (m : M) : M :=
  exchange i (c (f x)) (exchange i (c x) m)

theorem retained_colour [DecidableEq M] (f : S → S) (c : S → M) (i : M)
    (s : S) (n : Nat) :
    exchange i (c (pos f s n)) (memory f (localUpdate f c i) i s n) = c s := by
  induction n with
  | zero => simp [memory, pos, exchange]
  | succ n ih => simpa only [memory, pos, localUpdate, exchange_twice] using ih

theorem recorder_of_colour (f : S → S) (adm : S → Z → Prop) (i : M)
    (c : S → M) (ok : Proper adm c) : CanReadStart f adm i := by
  classical
  let read := fun (x : S) (m : M) (z : Z) =>
    if h : ∃ s, adm s z ∧ c s = exchange i (c x) m then some (Classical.choose h) else none
  refine ⟨localUpdate f c i, read, ?_⟩
  intro s z n hz
  have tag := retained_colour f c i s n
  have ex : ∃ t, adm t z ∧ c t = exchange i (c (pos f s n)) (memory f (localUpdate f c i) i s n) :=
    ⟨s, hz, tag.symm⟩
  simp only [read, dif_pos ex]
  exact congrArg some (ok _ s z (Classical.choose_spec ex).1 hz
    ((Classical.choose_spec ex).2.trans tag))

theorem recorder_iff_colour (f : S → S) (adm : S → Z → Prop) (i : M)
    (v : S) (lengthTo : S → Nat) (joins : ∀ s, pos f s (lengthTo s) = v) :
    CanReadStart f adm i ↔ ∃ c : S → M, Proper adm c := by
  constructor
  · rintro ⟨u, d, ok⟩
    refine ⟨fun s => memory f u i s (lengthTo s), ?_⟩
    intro s t z hs ht same
    have left := ok s z (lengthTo s) hs
    have right := ok t z (lengthTo t) ht
    rw [joins s] at left
    rw [joins t] at right
    change memory f u i s (lengthTo s) = memory f u i t (lengthTo t) at same
    rw [same] at left
    exact Option.some.inj (left.symm.trans right)
  · rintro ⟨c, h⟩
    exact recorder_of_colour f adm i c h


/-- Forward reachability permits a run of length zero. -/
def Reaches (f : S → S) (s t : S) : Prop := ∃ n, pos f s n = t

private theorem pos_add (f : S → S) (s : S) (n k : Nat) :
    pos f s (n + k) = pos f (pos f s n) k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg f ih

private theorem reach_trans {f : S → S} {a b c : S}
    (ab : Reaches f a b) (bc : Reaches f b c) : Reaches f a c := by
  obtain ⟨n, rfl⟩ := ab
  obtain ⟨k, rfl⟩ := bc
  exact ⟨n+k, pos_add f a n k⟩

/-- Two endpoints on one deterministic run are ordered by reachability. -/
private theorem orbit_order {f : S → S} {r a b : S}
    (ha : Reaches f r a) (hb : Reaches f r b) : Reaches f a b ∨ Reaches f b a := by
  obtain ⟨n, rfl⟩ := ha
  obtain ⟨k, rfl⟩ := hb
  by_cases h : n ≤ k
  · exact Or.inl ⟨k-n, (pos_add f r n (k-n)).symm.trans (by rw [show n+(k-n)=k by omega])⟩
  · exact Or.inr ⟨n-k, (pos_add f r k (n-k)).symm.trans (by rw [show k+(n-k)=n by omega])⟩

/-- Undirected connectivity using exactly the edges between x and f x. -/
inductive Connected (f : S → S) (s : S) : S → Prop where
  | refl : Connected f s s
  | forward {t} : Connected f s t → Connected f s (f t)
  | backward {t} : Connected f s (f t) → Connected f s t

private theorem connected_trans {f : S → S} {a b c : S}
    (ab : Connected f a b) (bc : Connected f b c) : Connected f a c := by
  induction bc with
  | refl => exact ab
  | forward _ ih => exact ih.forward
  | backward _ ih => exact ih.backward

private theorem connected_symm {f : S → S} {a b : S}
    (h : Connected f a b) : Connected f b a := by
  induction h with
  | refl => exact .refl
  | forward _ ih => exact connected_trans (.backward .refl) ih
  | backward _ ih => exact connected_trans (.forward .refl) ih

private theorem connected_pos (f : S → S) (s : S) (n : Nat) :
    Connected f s (pos f s n) := by
  induction n with
  | zero => exact .refl
  | succ _ ih => exact ih.forward

private theorem common_for_pair {f : S → S} {s t : S} (h : Connected f s t) :
    ∃ v, Reaches f s v ∧ Reaches f t v := by
  induction h with
  | refl => exact ⟨s, ⟨0,rfl⟩, ⟨0,rfl⟩⟩
  | @forward t _ ih =>
    obtain ⟨v, hs, ht⟩ := ih
    cases orbit_order (show Reaches f t (f t) from ⟨1,rfl⟩) ht with
    | inl h => exact ⟨v,hs,h⟩
    | inr h => exact ⟨f t,reach_trans hs h,⟨0,rfl⟩⟩
  | @backward t _ ih =>
    obtain ⟨v,hs,ht⟩ := ih
    exact ⟨v, hs, reach_trans (show Reaches f t (f t) from ⟨1,rfl⟩) ht⟩

/-- A finite component has a single endpoint attainable from every member,
possibly after different numbers of steps. The list enumerates the state set. -/
theorem component_common_endpoint (f : S → S) (states : List S)
    (allStates : ∀ s, s ∈ states) (r : S) :
    ∃ v, ∀ s, Connected f r s → Reaches f s v := by
  suffices h : ∀ xs : List S, ∃ v, Reaches f r v ∧
      ∀ s ∈ xs, Connected f r s → Reaches f s v by
    obtain ⟨v, _, hv⟩ := h states
    exact ⟨v, fun s => hv s (allStates s)⟩
  intro xs
  induction xs with
  | nil => exact ⟨r, ⟨0,rfl⟩, by simp⟩
  | cons x xs ih =>
    obtain ⟨v,rv,hv⟩ := ih
    by_cases hx : Connected f r x
    · obtain ⟨w,rw,xw⟩ := common_for_pair hx
      cases orbit_order rv rw with
      | inl vw =>
        refine ⟨w,rw,?_⟩
        intro s hs hc
        rcases List.mem_cons.mp hs with h | h
        · subst s; exact xw
        · exact reach_trans (hv s h hc) vw
      | inr wv =>
        refine ⟨v,rv,?_⟩
        intro s hs hc
        rcases List.mem_cons.mp hs with h | h
        · subst s; exact reach_trans xw wv
        · exact hv s h hc
    · refine ⟨v,rv,?_⟩
      intro s hs hc
      rcases List.mem_cons.mp hs with h | h
      · subst s; exact False.elim (hx hc)
      · exact hv s h hc

/-- A colouring on the indicated component. Values outside it are immaterial. -/
def ComponentColour (f : S → S) (adm : S → Z → Prop) (r : S) (M : Type) : Prop :=
  ∃ c : S → M, ∀ s t z, Connected f r s → Connected f r t →
    adm s z → adm t z → c s = c t → s = t

theorem recorder_iff_component_colours (f : S → S) (adm : S → Z → Prop)
    (states : List S) (allStates : ∀ s, s ∈ states) (i : M) :
    CanReadStart f adm i ↔ ∀ r, ComponentColour f adm r M := by
  classical
  constructor
  · rintro ⟨u,d,ok⟩ r
    obtain ⟨v,hv⟩ := component_common_endpoint f states allStates r
    let n := fun s => if h : Connected f r s then (hv s h).choose else 0
    have joins (s) (h : Connected f r s) : pos f s (n s) = v := by
      simpa [n,h] using (hv s h).choose_spec
    refine ⟨fun s => memory f u i s (n s), ?_⟩
    intro s t z hs ht as' at' eq
    have ls := ok s z (n s) as'
    have lt := ok t z (n t) at'
    rw [joins s hs] at ls
    rw [joins t ht] at lt
    change memory f u i s (n s) = memory f u i t (n t) at eq
    rw [eq] at ls
    exact Option.some.inj (ls.symm.trans lt)
  · intro colours
    -- Select one representative per component using the component predicate itself.
    let repOf := fun (p : S → Prop) (h : ∃ s, p s) => Classical.choose h
    let rep := fun s => repOf (Connected f s) ⟨s,.refl⟩
    have member (s) : Connected f s (rep s) := Classical.choose_spec _
    have same {s t} (h : Connected f s t) : rep s = rep t := by
      have eq : Connected f s = Connected f t := funext fun _ => propext
        ⟨connected_trans (connected_symm h), connected_trans h⟩
      dsimp only [rep]
      congr 1
    let c := fun s => (colours (rep s)).choose s
    let compatible := fun (z : Z × S) s => adm s z.1 ∧ Connected f z.2 s
    have proper : Proper (fun s z => compatible z s) c := by
      intro s t z hs ht eq
      have st := connected_trans (connected_symm hs.2) ht.2
      have e := same st
      change (colours (rep s)).choose s = (colours (rep t)).choose t at eq
      rw [← e] at eq
      exact (colours (rep s)).choose_spec s t z.1 (connected_symm (member s))
        (connected_trans (connected_symm (member s)) st) hs.1 ht.1 eq
    obtain ⟨u,d,ok⟩ := recorder_of_colour f _ i c proper
    exact ⟨u, fun x m z => d x m (z,x), fun s z n hz =>
      ok s (z,pos f s n) n ⟨hz, connected_symm (connected_pos f s n)⟩⟩

/-- Every inhabited set of natural budgets has a least feasible member. -/
private theorem least_budget (P : Nat → Prop) {n : Nat} (hn : P n) :
    ∃ k, P k ∧ ∀ j, P j → k ≤ j := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases smaller : ∃ j, j < n ∧ P j
    · obtain ⟨j,hj,hp⟩ := smaller
      exact ih j hj hp
    · exact ⟨n, hn, fun j h => by
        by_cases hj : n ≤ j
        · exact hj
        · exact False.elim (smaller ⟨j,by omega,h⟩)⟩

private theorem least_component_palette (f : S → S) (adm : S → Z → Prop)
    (states : List S) (allStates : ∀ s, s ∈ states) (r : S) :
    ∃ k, ComponentColour f adm r (Fin k) ∧
      ∀ j, ComponentColour f adm r (Fin j) → k ≤ j := by
  let idx := fun s => (List.mem_iff_get.mp (allStates s)).choose
  have back (s : S) : states.get (idx s) = s := (List.mem_iff_get.mp (allStates s)).choose_spec
  apply least_budget (n := states.length)
  exact ⟨idx, fun s t _ _ _ _ _ eq => (back s).symm.trans ((congrArg states.get eq).trans (back t))⟩

/-- Chromatic number of the shared-label graph induced on the component of r. -/
noncomputable def componentChi (f : S → S) (adm : S → Z → Prop)
    (states : List S) (allStates : ∀ s, s ∈ states) (r : S) : Nat :=
  (least_component_palette f adm states allStates r).choose

private theorem component_palette_iff (f : S → S) (adm : S → Z → Prop)
    (states : List S) (allStates : ∀ s, s ∈ states) (r : S) (k : Nat) :
    ComponentColour f adm r (Fin k) ↔ componentChi f adm states allStates r ≤ k := by
  obtain ⟨available, minimal⟩ := (least_component_palette f adm states allStates r).choose_spec
  refine ⟨minimal k, ?_⟩
  intro bound
  obtain ⟨c,proper⟩ := available
  refine ⟨fun s => ⟨(c s).val, Nat.lt_of_lt_of_le (c s).isLt bound⟩, ?_⟩
  intro s t z hs ht as' at' eq
  exact proper s t z hs ht as' at' (Fin.ext (congrArg (fun v : Fin k => v.val) eq))

private theorem palette_max_le (chi : S → Nat) (xs : List S) (k : Nat) :
    (xs.map chi).foldr max 0 ≤ k ↔ ∀ s ∈ xs, chi s ≤ k := by
  induction xs with
  | nil => simp
  | cons s xs ih => simp [Nat.max_le, ih]

/-- Corollary 2, including attainment: for nonempty finite motion, a k-state
recorder exists exactly at and above the maximum component chromatic number.
Enumerating every state repeats component values without changing the maximum. -/
theorem recorder_capacity_iff (f : S → S) (adm : S → Z → Prop) (start : S)
    (states : List S) (allStates : ∀ s, s ∈ states) (k : Nat) :
    (∃ i : Fin k, CanReadStart f adm i) ↔
      (states.map (componentChi f adm states allStates)).foldr max 0 ≤ k := by
  rw [palette_max_le]
  constructor
  · rintro ⟨i,recorder⟩ r _
    exact (component_palette_iff f adm states allStates r k).mp
      ((recorder_iff_component_colours f adm states allStates i).mp recorder r)
  · intro bound
    have cols (r : S) : ComponentColour f adm r (Fin k) :=
      (component_palette_iff f adm states allStates r k).mpr (bound r (allStates r))
    let i := (cols start).choose start
    exact ⟨i,(recorder_iff_component_colours f adm states allStates i).mpr cols⟩

end HistoricalRecovery
#print axioms HistoricalRecovery.exchange_twice
#print axioms HistoricalRecovery.retained_colour
#print axioms HistoricalRecovery.recorder_of_colour
#print axioms HistoricalRecovery.recorder_iff_colour
#print axioms HistoricalRecovery.component_common_endpoint
#print axioms HistoricalRecovery.recorder_iff_component_colours
#print axioms HistoricalRecovery.recorder_capacity_iff
