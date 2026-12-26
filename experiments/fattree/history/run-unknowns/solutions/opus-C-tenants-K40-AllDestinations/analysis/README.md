# Analysis scripts (Node.js)

Evidence and measurements for `../NOTES.md`; not part of the proof.

    node parse.js ../../../spec/tenants/k40/configs /tmp/k40.json   # parse the Cisco configs
    node reach.js /tmp/k40.json    # propagate every edge subnet through the route maps
    node lp.js /tmp/k40.json       # local preferences and communities set, per kind of link
    node cls.js /tmp/k40.json      # distinct policy pairs (≈ residual classes) per kind of link
    node cls2.js /tmp/k40.json     # the same, split by receiver pod / by receiver
    node acl.js /tmp/k40.json      # links whose policies use a community list of several lines

`reach.js` prints `bad 0 of 800`: every subnet reaches every edge router.
