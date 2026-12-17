**Correction, and results up to E = 10**

Two of my replies above explained the gap between reseeding at sinks and reseeding at sources by saying the splice rule is not symmetric under edge reversal. That was wrong, and it changes how the tables should be read.

**1. The rule is mirror symmetric.** Reverse every edge: the loop stays a loop, b → c becomes c → b, and the rule turns that into b → a → c, which is the mirror image of c → a → b. I checked all 36 million states with up to 10 edges: the successors of a mirrored state are always the mirrored successors. The two reseed rules are mirror images of each other too, so the two setups are one model seen in a mirror.

**2. The gap came from the update order.** My tables always moved to the smallest canonical successor, and that tie-break is not mirror symmetric. With the mirrored tie-break, the sink and source columns swap exactly, in every field, for E = 3 to 9. With the largest successor the picture roughly flips and becomes erratic. Share of states that keep recurring (sink / source):

| update order | E = 7 | E = 8 | E = 9 |
|---|---|---|---|
| smallest successor | 0.4% / 31% | 0.2% / 18% | 0.1% / 11% |
| mirrored smallest | 31% / 0.4% | 18% / 0.2% | 11% / 0.1% |
| largest successor | 78% / 0.05% | 19% / 0.08% | 69% / 0.11% |

**3. Every update order at once.** Put all moves in one graph: each state with a match points to all its splice successors, and each state without a match points to its reseeded state. A state is then *doomed* (every order eventually freezes it), *immortal* (no order can ever freeze it) or *contingent* (it depends on the order):

| E | states | doomed | contingent | immortal |
|---|---|---|---|---|
| 4 | 296 | 42.6% | 47.0% | 10.5% |
| 6 | 11,060 | 12.2% | 87.4% | 0.4% |
| 8 | 533,046 | 4.3% | 95.7% | 56 states |
| 9 | 3,999,187 | 2.8% | 97.2% | 211 states |
| 10 | 31,412,182 | 2.1% | 97.9% | 206 states |

This table is identical for both reseed rules and involves no policy. For almost every state, the rule does not decide between freezing and recurring forever; the update order does. That fits the side result in the original post (the rule is not causally invariant): at E = 9, 66% of states have more than one possible terminal state.

**4. What stands and what does not.** The numbers in my earlier replies were correct for the smallest-successor order, and under every fixed order I tried the forgetting is still front-loaded and then stops. Two statements do not stand: the asymmetry explanation, and "sparse universes do as well as before" (under that order, the recurring share among states with more vertices than edges falls from 82% at E = 6 to 59% at E = 10).

**How.** A C++ engine finds the same canonical form as the Python scripts by branch and bound instead of trying every permutation. It reproduces every published number for E ≤ 7, its state counts match an independent Burnside count for every E ≤ 10, and the all-orders classification was computed by two different routes that agree on every state for E ≤ 9. The corrected note ([CCC_CROSSOVER.md](https://github.com/walkthroughwonder/discrete-jacobian/blob/main/CCC_CROSSOVER.md)), the engine ([ccc_fast.cpp](https://github.com/walkthroughwonder/discrete-jacobian/blob/main/ccc_fast.cpp)) and its checks ([ccc_fast_check.py](https://github.com/walkthroughwonder/discrete-jacobian/blob/main/ccc_fast_check.py)) are in the repository.

Open now: actual probabilities under a random update order (an absorbing Markov chain on the move graph), and reseed rules that are not mirror images of each other. As before, this was done with substantial AI assistance (Claude, by Anthropic), and corrections are very welcome.
